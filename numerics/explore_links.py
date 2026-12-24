"""Exploration for `docs/GENERAL.md`: jamming of linkages with two shape variables. Not part of the tests.

`Links` is a tree of links with absolute angles on one contact point; `compass` is the walking robot of Or (2014).
Needs scipy.
"""

from concurrent.futures import ProcessPoolExecutor

import numpy as np
from scipy.optimize import brentq, minimize

box = [(0, np.pi), (-np.pi, np.pi)]


class Links:
    def __init__(s,m,L,I):                       # m_i masses, L_ij coefficients of link j in position of mass i, I_j inertia of link j
        m=np.array(m,float); L=np.array(L,float); M=m.sum(); m=m/M; s.I=np.diag(np.array(I,float)/M)
        s.s=m@L; D=L-s.s; s.kap=(D*m[:,None]).T@D
    def geo(s,f):
        d=f[...,:,None]-f[...,None,:]; return -s.s*np.sin(f), s.s*np.cos(f), s.kap*np.cos(d)+s.I, s.kap*np.sin(d)
    def muP(s,f):                                 # muP where Y K^-1 X < 0
        X,Y,K,_=s.geo(f); KY=np.linalg.solve(K,Y[...,None])[...,0]; a=(KY*X).sum(-1); return np.where(a<0,-(1+(KY*Y).sum(-1))/np.where(a<0,a,1),np.inf)
    def pbN(s,f,w,mu):
        X,Y,K,S=s.geo(f); C=(S*w[...,None,:]**2).sum(-1); G=np.linalg.solve(K,(Y+mu*X)[...,None])[...,0]; KC=np.linalg.solve(K,C[...,None])[...,0]
        p=1+(Y*G).sum(-1); b=-1+(s.s*np.sin(f)*w**2).sum(-1)+(Y*KC).sum(-1); return p,b,G,KC
    def Bdiag(s,f):
        X,Y,K,S=s.geo(f); KY=np.linalg.solve(K,Y); return s.s*np.sin(f)+KY@S
def minimum(M,box,n=241):
    g=[np.linspace(a,b,n) for a,b in box]; F=np.stack(np.meshgrid(*g,indexing='ij'),-1); v=M.muP(F); i=np.unravel_index(np.argmin(v),v.shape); f=F[i]
    r=minimize(lambda x:float(M.muP(np.array(x))),f,method='Nelder-Mead',options=dict(xatol=1e-11,fatol=1e-14,maxiter=4000)); return r.x,r.fun
def compass(m,mh,l,Ic):    # legs of length 2 l, centre of mass in the middle
    return Links([m,mh,m],[[l,0],[2*l,0],[2*l,l]],[Ic,Ic])
def gap(M,box,label,mu_fac=(1.002,1.02,1.1)):
    f0,mn=minimum(M,box); X,Y,K,_=M.geo(f0); B=M.Bdiag(f0); G=np.linalg.solve(K,Y+mn*X); c=2*B*G      # alpha3 = c.w
    d=np.array([-c[1],c[0]]); q=(B*d*d).sum()
    print(f'{label}: mu_min={mn:.5f} at {np.round(f0,4)}, B={np.round(B,3)}, c={np.round(c,3)}, B(w) for w _|_ c: {q:+.3f} ->', 'no gap predicted' if q>0 else 'gap predicted')
    return f0,mn
def jam(M,f0,mu,seed=1,n=4000):
    """search states with p=b=0, alpha1<alpha3<0 on the zero curve of p around f0; returns best (alpha1/alpha3, f, w)"""
    best=None
    for th in np.linspace(0,2*np.pi,181):
        e=np.array([np.cos(th),np.sin(th)]); P=lambda r:M.pbN(f0+r*e,np.zeros(2),mu)[0]
        rs=np.linspace(0,1.5,400); v=np.array([P(r) for r in rs]); i=np.where((v[:-1]<0)&(v[1:]>=0))[0]
        if len(i)==0: continue
        f=f0+brentq(P,rs[i[0]],rs[i[0]+1])*e; h=1e-6
        gp=np.array([(M.pbN(f+h*u,np.zeros(2),mu)[0]-M.pbN(f-h*u,np.zeros(2),mu)[0])/(2*h) for u in np.eye(2)])
        B=M.Bdiag(f); X,Y,K,_=M.geo(f); c=2*B*np.linalg.solve(K,Y+mu*X)
        t=np.linspace(0,2*np.pi,721); w=np.stack([np.cos(t),np.sin(t)],-1); q=(B*w*w).sum(-1); ok=q>1e-3
        w=w[ok]/np.sqrt(q[ok])[:,None]; a1=w@gp; a3=w@c; j=(a1<0)&(a3<0)&(a1<a3)
        if j.any():
            k=np.where(j)[0][np.argmin((a3/a1)[j])]; kap=1-a3[k]/a1[k]
            if best is None or kap>best[0]: best=(kap,f,w[k],a1[k],a3[k])
    return best
def simulate(M,f,w,mu,N0=5.,p0=1e-3,pend=1e-9):
    # start on the p>0 side of the state (f,w) with force N0; time variable x=-ln p, dt = -p dx / pdot
    lo,hi=0,1
    P=lambda s:M.pbN(f-s*w,w,mu)[0]-p0
    s=brentq(P,0,next(s for s in np.geomspace(1e-6,1,200) if P(s)>0)); f=f-s*w
    p,b,_,KC=M.pbN(f,w,mu); w=w*np.sqrt((1-p*N0)/(1+b))
    def rhs(y):
        f,w=y[:2],y[2:]; p,b,G,KC=M.pbN(f,w,mu); N=-b/p; h=1e-6
        pd=(M.pbN(f+h*w,w,mu)[0]-M.pbN(f-h*w,w,mu)[0])/(2*h); return np.concatenate([w,-G*N-KC])*(-p/pd),N,p
    y=np.concatenate([f,w]); x=0; dx=.02; out=[]
    while True:
        k1,N,p=rhs(y); out.append((p,N))
        if p<pend or N<0 or p>10*p0: return out
        k2=rhs(y+dx/2*k1)[0];k3=rhs(y+dx/2*k2)[0];k4=rhs(y+dx*k3)[0]; y=y+dx/6*(k1+2*k2+2*k3+k4)
def hand():                                    # stance leg horizontal, massless legs with point masses, mh=0
    M=compass(1,0,1,1e-9); out=[]
    for t2 in (.3,.7,1.1):
        f=np.array([np.pi,-np.pi/2-t2]); p=M.pbN(f,np.zeros(2),0.)[0]/2      # total mass 2
        out.append((round(p,5),round((3*np.cos(t2)**2+2)/np.cos(t2)**2,5)))
    return out
def run(a):                                    # muP does not change if the second leg turns by pi
    lab,M,up=a; f0,mn=minimum(M,box); f0[1]=f0[0] if up else f0[0]-np.pi; lo,hi=1.,None
    for fac in (1.15,1.3,1.5,1.8,2.2):
        if jam(M,f0,mn*fac): hi=fac; break
        lo=fac
    if hi is None: return f'{lab}: mu_min {mn:.4f}, no jamming state up to 2.2 mu_min'
    for _ in range(7):
        c=(lo+hi)/2
        if jam(M,f0,mn*c): hi=c
        else: lo=c
    r=jam(M,f0,mn*hi*1.05); o=np.array(simulate(M,r[1],r[2],mn*hi*1.05,p0=1e-4)); 
    return f'{lab}: mu_min {mn:.4f}, jamming states from {hi:.3f} mu_min = {mn*hi:.4f}; at 1.05 times this: force {o[0,1]:.1f} -> {o[-1,1]:.3g} (p={o[-1,0]:.0e}), predicted exponent {r[0]:.2f}'
if __name__=='__main__':
    print('hand check of p (ours, by hand):',hand())
    T=Links([1,.6],[[.5,0],[1,.4]],[.05,.03]); f0,mn=gap(T,box,'two-link'); gap(compass(1,2,1,.09),box,'compass')
    for fac in (1.02,1.002):
        kap,f,w,a1,a3=jam(T,f0,mn*fac); h=1e-6; KC=T.pbN(f,w,mn*fac)[3]
        a2=(T.pbN(f+h*w,w-h*KC,mn*fac)[1]-T.pbN(f-h*w,w+h*KC,mn*fac)[1])/(2*h); Ns=a2/(a3-a1)
        for k in (.8,1.25):
            o=np.array(simulate(T,f,w,mn*fac,N0=k*Ns,p0=1e-7,pend=1e-12))
            print('two-link, mu=%.3f mu_min, start at %.2f times the threshold force: %.3g -> %.3g'%(fac,k,o[0,1],o[-1,1]))
    cases=[(f'compass rho={r} mh={h} second leg '+('up' if up else 'down'),compass(1,h,1,r*r),up) for r,h in ((.3,2),(.4,.5),(.2,1)) for up in (0,1)]
    with ProcessPoolExecutor(3) as ex:
        for l in ex.map(run,cases): print(l)
