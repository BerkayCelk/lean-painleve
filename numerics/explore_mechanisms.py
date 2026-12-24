"""Exploration for `docs/GENERAL.md`: critical friction of mechanisms with one shape variable.

Prints the critical coefficient from the formula and the one measured from computed slip orbits, as the value at
which the growth exponent of the normal force near `p = 0` changes sign. Not part of the tests.
"""

import numpy as np
from numpy import cos, sin

def d(F,x,h=1e-5): return (F(x+h)-F(x-h))/(2*h)
def d2(F,x,h=1e-4): return (F(x+h)-2*F(x)+F(x-h))/h**2
class Mech:
    def __init__(s,X,Y,K): s.X,s.Y,s.K=X,Y,K
    def parts(s,f): return d(s.X,f),d(s.Y,f),s.K(f),d(s.K,f),d2(s.Y,f)
    def muP(s,f):
        x,y,k,_,_=s.parts(f); return -(k+y*y)/(x*y)
    def beta(s,f):
        x,y,k,k1,y2=s.parts(f); return -y2+k1*y/(2*k)
    def p(s,f,mu):
        x,y,k,_,_=s.parts(f); return 1+y*(y+mu*x)/k
    def ok(s,f):
        x,y,k,_,_=s.parts(f); b=s.beta(f); m1=d(s.muP,f,1e-4)
        return (b>0)&(x*y*y*m1/k>2*b), (b>0)
def rates(M,f,u,mu):
    x,y,k,k1,_=M.parts(f); N=(1-M.beta(f)*u)/M.p(f,mu)
    return 2*(-(mu*x+y)*N-k1*u/2)/k, N          # du/df with u = w^2, and N
mechs={'rod':(Mech(cos,sin,lambda f:1/3+0*f),0.05,1.5),
 'telescopic':(Mech(lambda f:(1+.15*cos(2*f))*cos(f),lambda f:(1+.15*cos(2*f))*sin(f),lambda f:.25+.1*sin(f)),0.05,1.3),
 'folding':(Mech(lambda f:cos(f)+.2*cos(2*f),lambda f:sin(f)+.1*sin(2*f),lambda f:.3+.1*cos(f)**2),0.05,1.2)}
def exponent(M,mu,lo,hi):
    g=np.linspace(lo,hi,20001); q=M.p(g,mu); i=np.where(q[1:]*q[:-1]<0)[0][0]; a,b=g[i],g[i+1]
    for _ in range(60):
        c=(a+b)/2
        if M.p(a,mu)*M.p(c,mu)<=0: b=c
        else: a=c
    fc=(a+b)/2; x=-np.log(1e-2); h=0.005; N=np.array([5.,10.,20.]); f=fc-np.exp(-x); u=(1-M.p(f,mu)*N)/M.beta(f); rec=[]
    def rhs(x,u):
        e=np.exp(-x); return e*rates(M,fc-e,u,mu)[0]
    n=0
    while x<11.5:
        if n%300==0: rec.append(rates(M,fc-np.exp(-x),u,mu)[1])
        k1=rhs(x,u);k2=rhs(x+h/2,u+h/2*k1);k3=rhs(x+h/2,u+h/2*k2);k4=rhs(x+h,u+h*k3); u=u+h/6*(k1+2*k2+2*k3+k4); x+=h; n+=1
    r=np.array(rec); diff=r[:,2]-r[:,0]                 # differences of orbits of a linear equation ~ exp(kappa x)
    return np.log(diff[-1]/diff[-2])/(300*h), r[-1]-r[-2]
for name,(M,lo,hi) in mechs.items():
    f=np.linspace(lo,hi,40001); x,y,*_=M.parts(f); dom=(x*y<0); mu=np.where(dom,M.muP(f),np.inf); good,_=M.ok(f)
    mn=mu.min(); mc=np.where(dom&good,mu,np.inf).min(); print(name,'mu_C/mu_min = %.4f'%(mc/mn))
    for fac in (0.5,0.8,0.95,1.05,1.2,1.5): print('   gap*%.2f  exponent %+.4f'%(fac,exponent(M,mn+fac*(mc-mn),lo,hi)[0]))
    # states p = b = 0 with alpha3 < alpha1 < 0 and alpha2 < 0, which are reached with a bounded force
    x,y,k,k1,_=M.parts(f); be=M.beta(f); G=(y+mu*x)/k; w=-np.sign(G)/np.sqrt(np.where(dom&(be>0),be,np.nan))
    a1=x*y*y*d(M.muP,f,1e-4)/k*w*G; a3=2*be*w*G; a2=d(M.beta,f,1e-4)*w**3-be*w**3*k1/k
    fin=(a3<a1)&(a1<0)&(a2<0); print('   bounded force for mu in',(mu[fin].min().round(4),mu[fin].max().round(4)) if fin.any() else None)
    # bisection for the measured critical value
    a,b=1.02*mn,1.3*mn
    for _ in range(14):
        c=(a+b)/2
        if exponent(M,c,lo,hi)[0]>0: b=c
        else: a=c
    print('   measured mu_C %.4f, formula %.4f'%((a+b)/2,mc))
