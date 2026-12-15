"""Finite tests for Sharp asymptotics for quantum erasure hypercontractivity.

Python 3.10+ and NumPy. The inequalities are proved in the manuscript.
These deterministic tests check formulas, limiting regimes and sample inputs.
"""
from fractions import Fraction
import math
import sys
import numpy as np

rng = np.random.default_rng(15122026)
stats = {}


def test(key, diff, tol=3e-9):
    diff = float(diff)
    assert math.isfinite(diff) and diff <= tol, (key, diff, tol)
    stats.setdefault(key, [0, 0.0])
    stats[key][0] += 1
    stats[key][1] = max(stats[key][1], diff)


def rand(n):
    return rng.normal(size=(n, n)) + 1j*rng.normal(size=(n, n))


def adj(x):
    return x.conj().T


def hs(x, y):
    return np.vdot(x, y).real


def norm(x, u):
    s = np.linalg.svd(x, compute_uv=False)
    if max(s) == 0:
        return 0.0
    return max(s)*sum((s/max(s))**u)**(1/u)


def pos(n, rank):
    x = rand(n)[:, :rank]
    return x @ adj(x)


def fp(x, power, sign=False):
    w, v = np.linalg.eigh((x+adj(x))/2)
    t = np.abs(w)**power
    if sign:
        t *= np.sign(w)
    return (v*t) @ adj(v)


def diagonal(w):
    return np.diag(w)


def sandwich(x, d):
    return d[:, None]*x*d[None, :]


def partial(x, wt, n):
    return np.einsum("i,ijik->jk", wt, x.reshape(len(wt), n, len(wt), n))


def candidate(m, p, q, eta):
    # Independent grid search for a lower bound on the one-site optimum.
    # Using a sampled maximum can under-estimate the exact norm.
    t = np.linspace(0.0, 1.0, 2001)
    vals = ((eta*(m+(1-m)*t**q)+(1-eta)*(m+(1-m)*t)**q)
            / (m+(1-m)*t**p)**(q/p))
    j = np.argmax(vals)
    return float(vals[j]), t[j]


def explicit(m, p, q):
    assert 1 < p <= 2 <= q and p < q
    d = 1/p-1/q
    c = (q-1)/(p-1)
    l = m**(-d)
    t = (c-1)*l*l/(c*l*l-1)
    return (1-t**(q/2))/(l**q-t**(q/2))


def omega_blocks(z, d, kind, p, adjoint=False):
    """Known norm-one CP maps. Last map is a weighted partial expectation."""
    if kind == 0:  # identity
        return z
    if kind == 1:  # pinching
        return z*np.kron(np.ones((d, d)), np.eye(4))
    rho = np.array([0.7, 0.3])**(1-1/p)
    if adjoint:
        return np.einsum('iajb,uv->iuajvb', z.reshape(d, 2, d, 2),
                         np.diag(rho)).reshape(d*4, d*4)
    return np.einsum('i,aiujiv->aujv', rho, z.reshape(d, 2, 2, d, 2, 2)).reshape(d*2, d*2)


def crossing(pi, p, q, kind, rank, boundary=False):
    d, n, m = len(pi), 4, min(pi)
    o = 2 if kind == 2 else n
    r, qp = p/(p-1), q/(q-1)
    delta = 1/p - 1/q
    l = m**(-delta)
    z = pos(d*n, rank)
    z /= norm(z, p)
    if boundary:
        z = np.kron(np.diag(pi**(1/p)), pos(n, n)) + 2e-3*z
        z = z/norm(z, p)
    dx = np.repeat(pi**(-delta/2), o)
    y = sandwich(omega_blocks(z, d, kind, p), dx)
    pz = partial(z, pi**(1/r), n)
    op = omega_blocks(pz, 1, kind, p)
    h = np.kron(np.diag(pi**(1/q)), op)
    b = y-h
    s = norm(pz, p)
    z0 = z - np.kron(np.diag(pi**(1/p)), pz)
    e = explicit(m, p, q)
    test("output identity", norm(partial(y, pi**(1/qp), o)-op, q))
    test("input BCL", s*s+(p-1)*norm(z0, p)**2-1)
    test("output BCL", (norm(y, q)**2-s*s-(q-1)*norm(b, q)**2)/l**2)
    test("weighted stability", norm(b, q)/l-norm(z0, p))
    test("explicit threshold", e*norm(y, q)**q+(1-e)*norm(op, q)**q-1)
    if abs(q-round(q)) < 1e-10 and p == 2:
        k = np.array([[norm(z[i*n:(i+1)*n, j*n:(j+1)*n], 2)
                      for j in range(d)] for i in range(d)])
        abs_k = fp(k, 1)
        test("integer moment", (norm(y, q)-norm(sandwich(abs_k, pi**(-delta/2)), q))/l)
        test("integer flag", norm(op, q)-np.dot(pi**0.5, np.diag(abs_k)).real)
    if p == 2:
        return
    ub = fp(pz/s, p-1)
    u = np.kron(np.diag(pi**(1/r)), ub)
    w = fp(b/norm(b, q), q-1, True)
    v0 = omega_blocks(sandwich(w, dx), d, kind, p, True)/l
    pv0 = partial(v0, pi**(1/p), n)
    v = v0 - np.kron(np.diag(pi**(1/r)), pv0)
    test("center witness", abs(hs(z, v)-norm(b, q)/l))
    test("orthogonality", abs(hs(fp(u, r-1), v)))
    test("correction", norm(pv0, r)-1/l)
    for power in [(r-2)/4, (r-2)/2]:
        test("overlap", norm(fp(u, power)@v0, r/(1+power))
             -m**min(power/r, delta/2))


def spectator(pi, p, q, rank):
    d, n, eta = len(pi), 3, float(rng.random())
    z = pos(d*n, rank)
    z /= norm(z, p)
    m, delta = min(pi), 1/p-1/q
    dx = np.repeat(pi**(-delta/2), n)
    y = sandwich(z, dx)
    pz = partial(z, pi**(1-1/p), n)
    scale = m**(q*delta)
    test("ALT", scale*(norm(y,q)**q-np.dot(dx**(2*q), np.diag(fp(z,q)).real)))
    val, t = candidate(m, p, q, eta)
    test("sampled one site", scale*(eta*norm(y,q)**q+(1-eta)*norm(pz,q)**q-val), 2e-7)
    x = np.full(d, t)
    x[np.argmin(pi)] = 1.
    x /= np.dot(pi, x**p)**(1/p)
    win = np.kron(np.diag(pi**(1/p)*x), np.diag([1.,0.,0.]))
    j = partial(win, pi**(1-1/p), n)
    out = eta*norm(sandwich(win, dx),q)**q+(1-eta)*norm(j,q)**q
    test("scalar witness", scale*abs(val-out))


def product(pi, p, q, eta, n, rank):
    """Direct weighted n-site product in observable coordinates."""
    d = len(pi)
    x = pos(d**n, rank)
    w = np.array([1.0])
    for _ in range(n):
        w = np.kron(w, pi)
    x /= norm(sandwich(x, w**(1/(2*p))), p)
    blocks = [(x.reshape([d]*(2*n)), 1.0)]
    for i in range(n-1, -1, -1):
        nxt = []
        for arr, prob in blocks:
            j = arr.ndim//2
            gone = np.tensordot(np.diagonal(arr, axis1=i, axis2=i+j), pi, axes=([-1],[0]))
            nxt.extend([(arr, prob*eta), (gone, prob*(1-eta))])
        blocks = nxt
    total = 0.
    for a, prob in blocks:
        w = np.array([1.0])
        for _ in range(a.ndim//2):
            w = np.kron(w, pi)
        total += prob*norm(sandwich(a.reshape(len(w),len(w)), w**(1/(2*q))), q)**q
    test("tensor power", total-1)


def test_majorant():
    # Equality witness with an entrywise majorant larger than |X|.
    x = np.array([[1.,1.,0.],[0.,1.,1.],[-1.,0.,1.]])
    rmat = np.where(np.abs(x)==0.,2/3,1.)
    p = 4/3
    test("strict compression gap",norm(x,p)+.01-norm(np.abs(x),p))
    test("raised entries",abs(norm(x,p)-norm(rmat,p)))
    u, s, vt = np.linalg.svd(rmat)
    gradient = (u*(s/norm(rmat,p))**(p-1))@vt
    test("majorant gradient", -np.min(gradient))
    test("majorant slack", abs(np.vdot(gradient,rmat-np.abs(x))))
    test("dual normalization", abs(norm(gradient,4)-1.))
    # Finite dual tests: no optimization routine is used to certify existence.
    for r in [2,4,6,8]:
        p = r/(r-1)
        for height,width in [(2,4),(3,3),(5,2)]:
            for _ in range(10):
                x = rand(2*max(height,width))[:2*height,:2*width]
                x /= norm(x,p)
                v = rng.uniform(0.,1.,size=(height,width))
                v /= norm(v,r)
                b = np.zeros_like(v)
                w = np.zeros_like(x)
                for i in range(height):
                    for j in range(width):
                        ij = np.s_[2*i:2*i+2,2*j:2*j+2]
                        u,s,vt = np.linalg.svd(x[ij])
                        b[i,j] = norm(x[ij],p)
                        w[ij] = v[i,j]*(u*(s/b[i,j])**(p-1))@vt
                test("even moment dual",norm(w,r)-1)
                test("block polar pairing",abs(hs(w,x)-hs(v,b)))
                test("scalar dual bound",hs(v,b)-1)


def test_parity():
    for r in [2.3,2.8,3.,3.5,4.6,5.]:
        n = math.floor(r)+2
        perm = np.roll(np.eye(n),1,axis=1)
        a = perm+perm.T
        if float(r).is_integer():
            c = 2*math.cos(math.pi/n)
            v, w = c*np.eye(n)+a,c*np.eye(n)-a
        else:
            v = np.eye(n)+.25*a
            w = v.copy()
            w[0,1] = w[1,0] = -.25
        eig, vecs = np.linalg.eigh(w)
        wp = (vecs*np.maximum(eig,0.))@vecs.T
        x = (vecs*np.maximum(eig,0.)**(r-1))@vecs.T
        p = r/(r-1)
        test("parity PSD", -np.linalg.eigvalsh(v).min())
        test("parity dual",abs(norm(wp,r)-hs(x,w)/norm(x,p)))
        assert norm(wp,r) > norm(v,r)+1.e-10,(r,eig)
        assert hs(np.abs(x),v) > norm(x,p)*norm(v,r)+1.e-10
        test("parity strict gap", norm(v,r)-norm(wp,r))


def erase_blocks(z, pi, eta, p, q):
    # Conjugated erasure on the left site, retaining a zero block at the endpoints.
    d = len(pi)
    n = len(z)//d
    y = np.zeros(((d+1)*n,(d+1)*n),dtype=complex)
    v = np.repeat(pi**((1/q-1/p)/2),n)
    y[:d*n,:d*n] = eta**(1/q)*sandwich(z,v)
    y[d*n:,d*n:] = (1-eta)**(1/q)*partial(z,pi**(1-1/p),n)
    return y


def erasure_pair(pi,tau,p,q):
    d,k = len(pi),len(tau)
    eta,eta2 = rng.random(2)
    a,t = candidate(min(pi),p,q,eta)
    b,u = candidate(min(tau),p,q,eta2)
    def diagonal_witness(w,f):
        v = np.full(len(w),f)
        v[np.argmin(w)] = 1.
        return np.diag(v*(w/np.dot(w,v**p))**(1/p))
    opt = np.kron(diagonal_witness(pi,t),diagonal_witness(tau,u))
    for x in [opt,pos(d*k,1),pos(d*k,d*k),rand(d*k)]:
        z = x/norm(x,p)
        y = erase_blocks(z,pi,eta,p,q)
        y = y.reshape(d+1,k,d+1,k).transpose(1,0,3,2).reshape(k*(d+1),-1)
        out = erase_blocks(y,tau,eta2,p,q)
        ratio = norm(out,q)/(a*b)**(1/q)
        if x is opt:
            test("two erasure witnesses",abs(ratio-1.))
        else:
            test("two erasure sampled",ratio-1.,3.e-7)


def test_products():
    for arr in ([.17,.18,.19,.21,.25], [.08,.2,.3,.42], [.001,.002,.997]):
        pi = np.array(arr)
        for r,q in [(2,3),(2,5),(3,2),(3,4),(4,3),(4,4),(6,5),(5,6)]:
            for _ in range(3):
                erasure_pair(pi,np.array([.11,.13,.76]),r/(r-1),q)
    for arr in ([1,1],[1,1,1],[1,1,1,250,310],[1,2,300,500]):
        pi = np.array(arr,dtype=float)
        pi /= pi.sum()
        for p,q in [(1.5,2.7),(1.7,2.3),(2.,2.45),(1.8,3.7)]:
            if len(arr)>3:
                b = min(x for x in arr if x>2)
                assert b >= ((q-1)/(p-1))**(1/(1/p-1/q))/4
            for _ in range(4):
                erasure_pair(pi,np.array([.06,.09,.32,.53]),p,q)


def test_linear():
    # Even-even case with a transpose and a complex Hilbert-space isometry
    # that sends E00 to itself, hence has p-to-q norm one across two.
    for k in [2,3]:
        for d in [2,3,5]:
            for r,q in [(2,2),(4,4),(6,2),(4,6)]:
                p = r/(r-1)
                m = np.zeros((k*k,k*k),dtype=complex)
                m[0,0] = 1.
                m[1:,1:] = np.linalg.qr(rand(k*k-1))[0]
                for trial in range(6):
                    x = rand(d*k)
                    if trial==0:
                        x[:,:] = 0.
                        x[0,0] = 1.
                    blocks = x.reshape(d,k,d,k).transpose(2,0,1,3).reshape(d*d,k*k)
                    out = (blocks@m.T).reshape(d,d,k,k).transpose(0,2,1,3).reshape(d*k,d*k)
                    test("even linear product",norm(out,q)/norm(x,p)-1.)
                    if trial==0:
                        test("linear equality",abs(norm(out,q)-1))


def main():
    print("Python",sys.version.split()[0],"NumPy",np.__version__,"seed 15122026")
    lhs = Fraction(1,14)+Fraction(6,7*2**8)
    assert lhs == Fraction(67,896) > Fraction(56,896) == Fraction(1,16)
    print("Uniform qubit p=2, q=8, eta=1/7, indicator:",lhs,"> 1/16")
    weights = [[.5,.5], [.01,.04,.95], [.25]*4, [.0001,.2999,.3,.4], [.12,.15,.18,.25,.30]]
    for w in weights:
        pi = np.array(w)
        for rank in [1,3,len(w)*3]:
            for p,q in [(1.25,1.7),(1.4,5.6),(2,8),(2.5,3.5),(3,6)]:
                spectator(pi,p,q,rank)
            for kind in range(3):
                for p,q in [(1.2,2),(1.5,2.6),(1.9,5.4),(2,3),(2,4),(2,7)]:
                    for bd in (False,True):
                        crossing(pi,p,q,kind,rank,bd)
        if len(w)<=4:
            for p,q in [(1.5,3.5),(2.,4.),(3.,6.)]:
                for n in (2,3):
                    eta = explicit(min(pi),min(p,2.),q if p<=2 else 2*q/p)
                    for rank in [1,len(pi)**n]:
                        product(pi,p,q,eta,n,rank)
    for q in (2.01,2.5,3,4,8,14):
        for p in (1.1,1.3,1.7,1.99,2.0):
            for exponent in (1,3,7,15,35,80):
                m = 2.**-exponent
                eta = explicit(m,p,q)
                ratio = eta*m**(1-q/p)
                test("constant", (1-math.exp(-(.25 if p==2 else 3*(p-1)/(11*p))))-ratio)
                test("indicator upper", ratio-1)
    test_majorant()
    test_parity()
    test_products()
    test_linear()
    print("Maximum positive residuals (rounded to 3 significant digits)")
    for name, (num, val) in sorted(stats.items()):
        print(f"{name:22s} {num:5d} {val:.3g}")
    print(sum(num for num,val in stats.values()),"finite checks passed. The limits are proved analytically.")


if __name__ == "__main__":
    main()
