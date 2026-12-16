"""A rational bracket for the nonuniform 3/2 to 5/2 example.
Run with Python >= 3.10. All sign comparisons are exact."""
from fractions import Fraction as Q

def sign(u):
    return (u>0)-(u<0)

def data(z):
    t=(z*z+19)/20
    p=(z**3+19)/20
    n=(z**5+19)/20
    w=z*(z+1)
    assert n+w*t==(1+w)*p
    # W = sqrt(T) (1+w)/((sqrt(T)+w) p^(2/3)).
    # Cubing both sides in W > 1 leaves A sqrt(T) > B.
    T=t**3
    A=T*(w+1)**3 - (T+3*w*w)*p*p
    B=w*(3*T+w*w)*p*p
    assert B>0
    return (sign(A*A*T-B*B) if A>0 else -1), T/(w*w)

def certificate():
    lo=Q('11.272640447731282')
    hi=Q('11.272640447731284')
    a,b=Q('0.1248594698875522'),Q('0.1248594698875523')
    sa,ka=data(lo)
    sb,kb=data(hi)
    assert sa==-1 and sb==1
    # The odds k = ((z^2+19)/20)^(3/2)/(z(z+1)) are increasing
    # on this interval. The derivative has sign z^3+2z^2-38z-19.
    assert lo**3+2*lo**2-38*hi-19>0
    assert (a/(1-a))**2 < ka < kb < (b/(1-b))**2
    assert Q('127.0724226638273') < lo*lo < hi*hi < Q('127.0724226638274')
    print('Exact signs of W-1:',sa,sb)
    print('127.0724226638273 < critical ratio < 127.0724226638274')
    print('0.1248594698875522 < critical retention < 0.1248594698875523')

if __name__=='__main__':
    certificate()
