"""Checks independent of the analytic argument and the Lean development.
Run with Python >=3.10 and NumPy. Quantities along sharp tests are computed
directly from the block maps, using the ordinary (unnormalized) Schatten norm.
"""
from math import exp, log, expm1, log1p, sqrt
from collections import Counter
import numpy as np
rng=np.random.default_rng(17122026)
stats=Counter()

def check(k,x,y,tol=5e-9):
    stats[k]+=1
    if not(np.isfinite(x) and np.isfinite(y) and x<=y+tol*max(1,abs(x),abs(y))):
        raise ValueError((k,x,y))
def equal(k,x,y):check(k,abs(x-y)/max(1,abs(x),abs(y)),0)
def norm(A,p):
    s=np.linalg.svd(A,compute_uv=False)
    return float(s[0]*sum((s/s[0])**p)**(1/p)) if s[0] else 0.
def draw(k,l):
    return rng.normal(size=(k,l))+1j*rng.normal(size=(k,l))

def profile(t,v,m,u):
    L=(1-m)/m
    if t<=v/sqrt(L):
        return m**(1/u-.5)*np.hypot(t,v)
    a=t+v*sqrt(L)
    b=t-v/sqrt(L)
    if a>=b*L**(2/u):
        return a*(m+(1-m)*(b/a)**u)**(1/u)
    gamma=expm1((2-2/u)*log(L))*L**(2/u-1)/expm1(2/u*log(L)) if L!=1 else u-1
    return sqrt(t*t+gamma*v*v)

def value(y,m,p,q,eta):
    # use y = smaller/larger so no large powers of r are needed
    return (eta*(m+(1-m)*y**q)+(1-eta)*(m+(1-m)*y)**q)**(1/q)/(m+(1-m)*y**p)**(1/p)

def logK(x,m,p,q):
    return ((q-1)*(x+log(m+(1-m)*exp(-x)))+
            log(-expm1((1-p)*x)) - log(-expm1((p-q)*x))-(q-p)*x)
def stationary(x,m,p,q):
    h=logK(x,m,p,q)
    eta=1/(1+exp(-h))
    return value(exp(-x),m,p,q,eta),eta

def threshold(m,p,q):
    if m==.5 and q<=2*p+2:
        return 0., (p-1)/(q-1)
    lo,hi=0.,.5
    while stationary(hi,m,p,q)[0]<=1:
        hi*=2
        assert hi<1000
    for _ in range(72):
        mid=(lo+hi)/2
        if stationary(mid,m,p,q)[0]<1:lo=mid
        else:hi=mid
    return hi,stationary(hi,m,p,q)[1]
def optimum(m,p,q,eta):
    xc,th=threshold(m,p,q)
    if eta<=th:return 1.,1.
    if eta>=1:return m**(1/q-1/p),0.
    lo,hi=xc,max(xc+1,1.)
    z=log(eta/(1-eta))
    while logK(hi,m,p,q)<z:
        hi*=2
        assert hi<1000
    for _ in range(72):
        mid=(lo+hi)/2
        if logK(mid,m,p,q)<z:lo=mid
        else:hi=mid
    y=exp(-hi)
    return value(y,m,p,q,eta),y

def scalar():
    for p,q in [(1.25,1.7),(1.05,2),(1.25,2.6),(1.5,2.5),(1.6,4.3),(2,2.3),(2,6),
                (2,6.9),(2.4,3.1),(3,6),(3,9),(6,21)]:
        for m in [.0001,.02,.12,.29,.42,.5]:
            xc,u=threshold(m,p,q)
            check('threshold lower',0,u)
            check('threshold upper',u,min((p-1)/(q-1),m**(q/p-1)))
            if p<=2<=q and m<.5:check('second contact',2/p*log((1-m)/m),xc,1e-7)
            if xc:equal('stationary crossing',value(exp(-xc),m,p,q,u),1.)
            # Independent scans in the reciprocal variable.
            for eta in [0,u*.81,u,(1+u)/2,1.]:
                z,y=optimum(m,p,q,eta)
                equal('attainment',z,value(y,m,p,q,eta))
                for w in np.r_[np.linspace(0,1,81),np.geomspace(1e-13,.99,91)]:
                    check('scalar maximum',value(w,m,p,q,eta),z)
                if p<=2<=q:
                    L=(1-m)/m
                    for v in np.linspace(0,sqrt(L),79):
                        top=profile(1,v,m,q)
                        bottom=profile(1,v,m,p)
                        bound=(eta*top**q+1-eta)**(1/q)/bottom
                        check('joint envelope',bound,z)
    for p,q in [(1.5,2.5),(1.8,2.1),(2.,4.),(1.31,10.1)]:
        for m in [.001,.05,.18,.31,.42]:
            c=np.log((1-m)/m)
            gamma=expm1((2-2/p)*c)*exp((2/p-1)*c)/expm1(2*c/p)
            last=0
            for z in np.geomspace(.02,1,65):
                r=exp(2*c*z/p)
                t=1-m+m*r
                S=t*t+gamma*m*(1-m)*(r-1)**2
                h=(1-m+m*r**q-t**q)/(S**(q/2)-t**q)
                check('monotone secant',last,h,5e-6)
                last=h

def sample(pi,k,p,q,eta,X):
    d=len(pi)
    # Omega is rectangular transposition, of exact p->q norm one.
    rr=np.split(X,d,axis=0)
    blocks=[np.split(Y,d,axis=1)for Y in rr]
    m=min(pi)
    weights=np.outer(pi,pi)
    B=weights**((.5-1/p)/2)*np.array([[norm(Y,p)for Y in row]for row in blocks])
    tau=np.sum(np.sqrt(pi)*np.diag(B))
    v=np.linalg.norm(B-tau*np.diag(np.sqrt(pi)))
    keep=np.block([[Y.T*weights[i,j]**((1/q-1/p)/2)
                   for j,Y in enumerate(row)]for i,row in enumerate(blocks)])
    drop=sum(pi[i]**(1-1/p)*blocks[i][i]for i in range(d)).T
    out=(eta*norm(keep,q)**q+(1-eta)*norm(drop,q)**q)**(1/q)
    inp=norm(X,p)
    check('retained upper',norm(keep,q),profile(tau,v,m,q))
    check('erased upper',norm(drop,q),tau)
    check('dual input',profile(tau,v,m,p),inp)
    check('partner bound',out,k*inp)
    return out/inp

def matrices():
    for weights in [[.5,.5],[.05,.051,.052,.847],[.2,.2001,.2002,.3997],
                    [.11,.11,.11,.21,.46],[.0003,.0004,.9993],[.1]*10]:
        pi=np.array(weights)
        d=len(pi)
        equal('weights',sum(pi),1)
        for p,q in [(1.18,2.6),(1.5,2.5),(1.9,3.79),(2,2.1),(2.,6.9),(1.7,2)]:
            _,th=threshold(pi[0],p,q)
            for eta in [0,th*.84,th,.71,.93,1]:
                opt,y=optimum(pi[0],p,q,eta)
                rank_one=draw(2,1)@draw(1,3)
                h=pi**(1/p)*np.r_[1,np.full(d-1,y)]
                X=np.kron(np.diag(h),rank_one)
                equal('sharp tensor',sample(pi,opt,p,q,eta,X),opt)
                for _ in range(3):
                    R=draw(2*d,3*d)
                    sample(pi,opt,p,q,eta,R)
                    sample(pi,opt,p,q,eta,X+.003*R)
                    sample(pi,opt,p,q,eta,R@R.conj().T)
                    sample(pi,opt,p,q,eta,np.kron(np.diag(pi**(1/p)),rank_one)+.003*R)
                    for i in range(d):R[2*i:2*i+2,3*i:3*i+3]=0
                    sample(pi,opt,p,q,eta,R)
if __name__=='__main__':
    scalar()
    matrices()
    for k,n in sorted(stats.items()):print(k,n)
    print('All',sum(stats.values()),'checks passed.')