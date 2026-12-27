"""Sturm sign queries for all real ASY parameters. Python standard library only.

No floating-point numbers, root boxes, finite-field root searches, or external CAS.
Lists contain integer coefficients in ascending degree order.
"""
import json,sys,math
from pathlib import Path
P=(1000000007,1000000087)
def trim(a):
    while a and not a[-1]:a.pop()
    return a
def mult(*args):
    a=[1]
    for x in args:
        if isinstance(x,int):
            a=trim([x*b for b in a]);continue
        w=[0]*(len(a)+len(x)-1)
        for i,b in enumerate(a):
            if b:
                for j,c in enumerate(x):w[i+j]+=b*c
        a=trim(w)
    return a
def add(*args):
    w=[0]*max(map(len,args))
    for a in args:
        for i,b in enumerate(a):w[i]+=b
    return trim(w)
def primitive(a):
    d=math.gcd(*a)
    if not d:return [],0
    return [b//d for b in a],d
def modrem(a,b,p):
    x=trim([c%p for c in a])
    y=trim([c%p for c in b])
    assert len(y)==len(b)
    r=pow(y[-1],-1,p)
    while len(x)>=len(y):
        c=(x[-1]*r)%p
        i=len(x)-len(y)
        for j,d in enumerate(y):x[i+j]=(x[i+j]-c*d)%p
        trim(x)
    return x
def prem(a,b):
    # Positive multiplier on a preserves the sign of the ordinary remainder.
    t=a[:];scale=1;den=abs(b[-1]);s=1 if b[-1]>0 else -1
    u=[0]*max(0,len(a)-len(b)+1)
    while len(t)>=len(b):
        k=len(t)-len(b)
        f=s*t[-1]
        scale*=den
        t=[den*c for c in t]
        u=[den*c for c in u];u[k]+=f
        for j,v in enumerate(b):t[k+j]-=f*v
        trim(t)
    r,d=primitive(t)
    assert scale>0 and d>0
    assert add(mult(u,b),mult(d,r))==mult(scale,a)
    for p in P:
        assert scale%p and d%p
        lhs=modrem(a,b,p)
        c=(d*pow(scale,-1,p))%p
        assert lhs==trim([(v*c)%p for v in r])
    return r
def changes(seq):return sum(v!=w for v,w in zip(seq,seq[1:]))
def index(entries):
    plus=[s for d,s in entries]
    minus=[s if d%2==0 else -s for d,s in entries]
    return changes(minus)-changes(plus)
def query(F,df,g):
    a=F
    b=prem(mult(df,g),a)
    entries=[]
    size=0
    while True:
        assert a and b and len(a)>len(b)
        entries.append([len(a)-1,1 if a[-1]>0 else -1])
        size=max(size,max(abs(c).bit_length() for c in a))
        if len(b)==1:
            entries.append([0,1 if b[0]>0 else -1])
            break
        r=prem(a,b)
        a,b=b,[-t for t in r]
    return dict(query=index(entries),leading=entries,bits=size)
def forms():
    a=Path('data/inv1000000009.json').read_bytes()
    assert a==Path('data/inv1000000033.json').read_bytes()
    o=json.loads(a)
    F,c=o['F'];h,ch=o['H'];r,cr=o['R']
    assert len(F)==70 and math.gcd(*F)==1 and c==F[-1]>0 and min(ch,cr)>0
    df=[i*v for i,v in enumerate(F)][1:]
    # h=H/D, r=R/D, D=F' times a positive constant.
    x=[0,1];D=mult(df,ch,cr);H=mult(h,c,cr);R=mult(r,c,ch)
    # Translate G(z) by z=y+s: y^3+2s y^2+(s^2-4r)y-h.
    # Discriminant = 16r(s^2-4r)^2+4s(36r-s^2)h-27h^2.
    A=add(mult(x,x,D),mult(-4,R))
    B=add(mult(36,R),mult(-1,x,x,D))
    Delta=add(mult(16,R,D,A,A),mult(4,x,B,H,D,D),mult(-27,H,H,D,D))
    T=mult(H,D)
    d={'1':[1],'s':x,'h':T,'disc':Delta,'s*disc':mult(x,Delta),'h*disc':mult(T,Delta)}
    return F,df,{k:primitive(v)[0] for k,v in d.items()}
def verify(rows):
    values={key:val['query'] for key,val in rows.items()}
    for row in rows.values():
        assert index(row['leading'])==row['query']
    n=values['1'];d=values['disc']
    assert n==3 and d==-1
    assert (n+d)//2==1
    for y in ['s','h']:
        assert values[y]+values[y+'*disc']==-2
def run():
    for p in P:assert all(p%i for i in range(2,math.isqrt(p)+1))
    F,df,d=forms()
    rows={}
    for key,g in d.items():
        row=query(F,df,g)
        print(key,'query',row['query'],'chain length',len(row['leading']),'max bits',row['bits'])
        rows[key]=row
    verify(rows)
    # Change the sign of an entire sign query and then corrupt just its recorded value.
    bad=rows.copy()
    bad['disc']=query(F,df,mult(-1,d['disc']))
    assert bad['disc']['query']==1
    for obj in [bad,dict(rows,s=dict(rows['s'],query=rows['s']['query']+1))]:
        try:verify(obj)
        except AssertionError:pass
        else:raise AssertionError('altered sign accepted')
    print('integer pseudo-divisions and both held-out Euclidean remainder sequences PASS',P)
    print('3 real roots; exactly one with positive discriminant, both s,h negative there. Two tamper tests rejected.')
    return rows
if __name__=='__main__':
    assert __debug__
    t=run()
    if len(sys.argv)>1:Path(sys.argv[1]).write_text(json.dumps(t,separators=(',',':'))+'\n')
