"""Short integer audit of the real A mass list and equal-mass overlap.
Read the independently generated isolations. No floating arithmetic.
"""
from itertools import product
from pathlib import Path
from copy import deepcopy
import json,sys
HELD=(1000000087,1000000123)
D=10**12
def add(a,b):
    return [(a[i] if i<len(a) else 0)+(b[i] if i<len(b) else 0) for i in range(max(len(a),len(b)))]
def mul(a,b):
    c=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):c[i+j]+=x*y
    return c
def fill(f,num,den):
    t=[0];q=[1]
    for a in reversed(f):
        t=add(mul(t,num),[a*x for x in q]);q=mul(q,den)
    while t and t[-1]==0:t.pop()
    return t
def val(f,x):return sum(a*x**i for i,a in enumerate(f))
def check_reflection(inner,end,U):
    f=inner['real']['equal'];g=end['real']['equal']
    assert len(f)==len(g)==8
    # u_inner = u_end/(u_end - 1), a projective involution.
    assert fill(g,[0,1],[-1,1])==[-x for x in f]
    assert 2*U<inner['u'][0]<inner['u'][1] and 10*inner['u'][1]<21*U
    assert 11*end['u'][0]>21*U and end['u'][1]<2*U
    # There is only one root in (2,21/10).
    f0=fill(f,[20,21],[10,10])
    sg=[x>0 for x in f0 if x]
    assert sum(x!=y for x,y in zip(sg,sg[1:]))==1
    for p in HELD:
        for x in (3,5,7):
            assert (val(f,x)+(x-1)**7*val(g,x*pow(x-1,-1,p)%p))%p==0
            assert (val(f0,x)-(10+10*x)**7*val(f,(20+21*x)*pow(10+10*x,-1,p)%p))%p==0
def norm_identity():
    # Encode four symbols as x, x^9, x^81, x^729 with no carry at total degree 8.
    def times(a,b):
        z={}
        for i,x in a.items():
            for j,y in b.items():z[i+j]=z.get(i+j,0)+x*y
        return {i:x for i,x in z.items() if x}
    L={0:1}
    for a in product((-1,1),repeat=3):L=times(L,{9**i:x for i,x in enumerate((1,*a))})
    S={2*9**i:1 for i in range(4)}
    B=times(S,S)
    for j in range(4):B[4*9**j]-=2
    R=times(B,B);k=2*sum(9**i for i in range(4));R[k]=R.get(k,0)-64
    R={i:x for i,x in R.items() if x}
    assert L==R
    for p in HELD:
        x=1331
        t=[pow(x,9**i,p) for i in range(4)]
        a=1
        for s in product((-1,1),repeat=3):
            a=a*sum(u*v for u,v in zip(t,(1,*s)))%p
        assert a==sum(z*pow(x,i,p) for i,z in R.items())%p
        assert a!=(sum(z*pow(x,i,p) for i,z in R.items())+pow(x,k,p))%p
def dec(n,d=12):
    return ('-' if n<0 else '')+str(abs(n)//10**d)+'.'+str(abs(n)%10**d).zfill(d)
def check(c,k,sq):
    U=c['den'];assert U==k['den']==1<<1024
    assert c['held']==k['held']==list(HELD)
    def cell(t):
        a,b=t
        if a==b==U:return '1（精确）'
        assert a<b and (b-a)*2**48<U
        q=a*D//U
        assert q*U<a*D<=b*D<(q+1)*U
        return dec(q)
    intervals=[]
    def put(t):
        assert t[0]>0
        if t!=[U,U]:intervals.append(t)
        return cell(t)
    def floor3(n):return dec((n*1000-1)//U,3)
    C=[];K=[];cs=[]
    cc=[(0,2,4,0),(0,3,3,3),(5,4,2,0),(5,6,3,3),(5,7,4,4)]
    assert len(c['cases'])==len(cc)
    for h,(i,v,q,num) in zip(c['cases'],cc):
        assert (h['orbit'],h['eps'],len(h['roots']))==(i,v,q)
        assert sum(r['real'] is not None for r in h['roots'])==num
        for j,row in enumerate(h['roots']):
            a=row['real']
            if not a:continue
            eq=a['equal'] is not None
            if eq:
                cs.append(row)
                assert a['m']==[U,U] and row['m'][0]<=U<=row['m'][1]
            else:assert row['m']==a['m']
            mm=put(a['m']);hh=a['hits']
            assert len(set(tuple(t['phase']) for t in hh))==len(hh)==(4 if eq else 1)
            assert all(t['det2'][0]>90*U and 5*t['tau2sq'][0]>7*U for t in hh)
            C.append((a['m'][0],(mm,'内部' if i==0 else '端点',f'{i}/{v}/{j}',cell(row['u']),cell(row['v']),str(len(hh)),floor3(min(t['tau2sq'][0] for t in hh)))))
    assert len(cs)==2
    check_reflection(cs[0],cs[1],U)
    assert len(k['parts'])==6
    for i,h in enumerate(k['parts']):
        assert len(h['roots'])==[8,18,14,16,0,0][i]
        assert h['physical']==[j for j,row in enumerate(h['roots']) if row['positive']]
        assert len(h['physical'])==[0,4,2,3,0,0][i]
        for j in h['physical']:
            row=h['roots'][j]
            t=row['order2'];a=row['positive']
            mm=put(a[0])
            assert t['det2'][0]*25000000>U and t['mag2'][0]*40>U
            assert all(s in (1,-1) for s in t['sig']) and len(t['sig'])==3
            g=a[3]
            if g[1]<0:kind='特殊点在内'
            elif g[0]>2*U:kind='单位点在内'
            else:
                assert g[0]>0 and g[1]<2*U
                kind='凸'
            K.append((a[0][0],(mm,kind,f'{i}/{j}',cell(row['x']),cell(row['y']),''.join('+' if v>0 else '−' for v in t['sig']),floor3(t['mag2'][0]))))
    assert len(C)==10 and len(K)==9 and len(intervals)==17
    assert sum(t[1][1]=='凸' for t in K)==4 and sum(t[1][1]=='特殊点在内' for t in K)==3
    intervals.append([U,U]);intervals.sort()
    assert all(b*D//U<c*D//U for (a,b),(c,d) in zip(intervals,intervals[1:]))
    assert set(sq)=={'0','1000000007','1000000009'}
    assert sq['0']==sq['1000000007']==sq['1000000009']
    assert sorted(sq['0'])==[[e,f,k,4] for e,f,k in product((-1,1),(-1,1),(0,1))]
    def table(H,Z):
        return '\n'.join(['| '+' | '.join(H)+' |','|'+'---|'*len(H)]+['| '+' | '.join(t)+' |' for _,t in sorted(Z)])
    return '\n'.join(['# Orbit A 实核的一阶正质量清单','',
        '下表中“精确”以外的质量和坐标值均为严格下端点，真值在所列值与该值加上 '+r'\(10^{-12}\)'+' 之间。最后一列是相应规范下二阶系数模平方的严格下界。证明及符号定义见 [REAL_MASSES.md](../REAL_MASSES.md)。','',
        '## 共线','',
        table(['质量','特殊点','轨道/相位/根','u','v','相容相位数','二阶模平方大于'],C),'',
        '等质量时两种标记表示同一无标号形状。','',
        '## 非共线的非正方形核','',
        table(['质量','形状','投影/根','x','y','相对号','二阶模平方大于'],K),'',
        '另有质量 1 的正方形。它的一至三阶均为零，第四阶非零。两表和正方形合计恰有 18 个不同的正质量。',''])
def run():
    read=lambda f:json.loads(Path('data/'+f+'.json').read_text())
    c,k,s=map(read,['coll_real','kite_real','square_alt'])
    norm_identity()
    T=check(c,k,s)
    for j in (0,1,2):
        a,b,t=deepcopy((c,k,s))
        if j==0:a['cases'][1]['roots'][1]['real']['equal'][0]+=1
        if j==1:b['parts'][1]['physical'].pop()
        if j==2:t['0'][0][3]=3
        try:check(a,b,t)
        except AssertionError:pass
        else:raise ValueError('bad list accepted')
    print('18 disjoint positive masses, 2 reflected labels at mass 1, 9 non-square kites and square. PASS')
    print('two homogeneous checks and sign norm',HELD,'changed reflection, removed shape and altered order rejected')
    return T
if __name__=='__main__':
    assert __debug__
    s=run()
    if len(sys.argv)>1:Path(sys.argv[1]).write_text(s)
