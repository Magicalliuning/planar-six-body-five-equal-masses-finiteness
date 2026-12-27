"""Check a file-to-run index. This is provenance bookkeeping, not a mathematical test.

Without arguments only the delivered files and logs are read. --source compares
with the original per-mode workdirs inside this specific WSL2 slot, as at release.
"""
from pathlib import Path
from hashlib import sha256
from datetime import datetime
import ast,sys,re,io,json,tarfile
from functools import cache
from collections import Counter
if not __debug__:raise RuntimeError('do not disable assertions')
base=Path('.')
release=Path(__file__).resolve().parent.parent
def digest(f):return sha256(f.read_bytes()).hexdigest()
def records():
    tab={}
    def group(mode,label,files,scripts=''):
        for f in files.split():
            x=f if '.' in f else f+'.json'
            assert x not in tab,x
            tab[x]=(mode,label,[(s if '.' in s else s+'.py') for s in (scripts or label).split()])
    for f in ('chart orbit_map torque_exact projection_bound gap_identity lift79 physical real_asy '
              'square square_alt zero twist rectangle asum acyclic stress_local first_mass '
              'mass_identity mass_bounds mass_degrees').split():
        group('compact',f,f,f+' diagram88.json' if f=='chart' else f)
    for f in ('compact','real','match'):
        group('compact',f+'_inv','inv_'+f)
    for f in ('bcol','bextend','bpairs'):
        group('regenerate-b',f,f)
    for q in ('1000000009','1000000033'):
        group('regenerate-b','project'+q,'bs'+q,'bproject grid.cpp')
        group('regenerate-b','side'+q,'bside'+q,'bside grid.cpp')
        group('regenerate-b','solve'+q,' '.join('bs_fiber'+q+'_'+str(i) for i in range(3)),'bsolve grid.cpp bcheck')
        group('regenerate-b','reconstruct'+q,'inv'+q,'reconstruct')
        group('regenerate-kite','kite'+q,' '.join('ku'+str(i)+'_'+q for i in range(6)),'verify_kite')
    group('regenerate-b','aux_inv','inv_aux')
    group('rational','verify_inv','inv_check')
    group('sturm','real_sturm','real_sturm')
    group('residues','asy_residues','asy_residues','asy_residues asy_residues.cpp')
    for t in ('asy79_direct','asy79_degree','asy79_polys'):group('asy79',t,t)
    group('regenerate-coll','collinear',' '.join('coll'+str(i) for i in range(6)),'collinear coll_res.cpp')
    group('regenerate-coll','vc7','coll_checks7','verify_coll')
    group('regenerate-coll','vc9','coll_checks','verify_coll')
    group('local-coll','coll_small','coll_small')
    group('border','border','border')
    group('regenerate-kite','make_kite',' '.join('kite'+str(i) for i in range(6)),'make_kite kite_res.cpp')
    group('regenerate-kite','boundary_kite',' '.join('kb'+str(i) for i in range(6)))
    for name in ('coll','kite'):group('regenerate-'+name,'held_'+name,'held_'+name,'held hold.cpp')
    group('regenerate-trap','make_trap','trap','make_trap trap_res.cpp')
    group('regenerate-trap','verify_trap','trap_checks','verify_trap grid.cpp hold.cpp')
    group('repeated','repeated','repeated','repeated grid.cpp')
    group('repeated','repeated_mass','repeated_mass')
    group('regenerate-energy','gap_generate','gaps gaps.hex','gaps')
    for name in ('energy','energyB','energy42'):
        group('regenerate-energy',name+'.gen',name+'.tree','energy.cpp dyad.hpp')
        group('regenerate-energy',name+'.cover',name+'_coverage','energy_cover energy.cpp dyad.hpp')
        if name!='energy42':group('regenerate-energy',name+'.independent',name+'_independent','energy_independent')
    group('tree42','energy42.python','energy42_independent','energy_independent')
    group('high-energy','high_energy','high_energy','high_energy diagram88.json')
    group('energy-audit','energy_audit','energy_audit','energy_audit diagram88.json')
    group('MINI','fresh_mini','mini','mini diagram88.json')
    group('real-core','concave','concave.tree','concave.cpp')
    for f in ('concave_check','concave_example'):group('real-core',f,f)
    for f in ('coll','kite'):group('real-'+f,f+'_real',f+'_real',f+'_real narrow.cpp')
    group('real-list','real_list','real_list.md')
    for f in ('real_contract','point_border'):group('points',f,f)
    group('fourier','square_fourier','square_fourier')
    return tab
@cache
def children(name):
    todo=[]
    path=release/'cert'/name
    assert path.is_file(),path
    if name.endswith('.py'):
        for node in ast.walk(ast.parse(path.read_text())):
            if isinstance(node,ast.Import):direct=[alias.name for alias in node.names]
            elif isinstance(node,ast.ImportFrom):direct=[node.module]
            else:continue
            for n in direct:
                if (release/'cert'/(n+'.py')).exists():todo.append(n+'.py')
    elif name.endswith(('.cpp','.hpp')):
        todo.extend(re.findall(r'#include\s*"([^"]+)"',path.read_text()))
    return tuple(todo)
def deps(names):
    seen=set()
    todo=names.copy()
    while todo:
        name=todo.pop()
        if name in seen:continue
        seen.add(name)
        todo.extend(children(name))
    return sorted(seen)
def readlog(mode):
    path=release/'logs'/('new_'+mode if mode!='MINI' else 'fresh_mini')
    rows=path.read_text().splitlines()
    assert all(not s.startswith('Traceback ') for s in rows)
    guard=[s for s in rows if ' MemAvailable=' in s]
    assert guard and all(int(s.split('=')[-1].split()[0])>=12582912 for s in guard)
    if mode=='MINI':
        assert rows[-1].startswith('MINI PASS')
        t=Path(next(s for s in rows if s.startswith('Temporary output ')).split()[-1])
        assert t.parent.name=='no88_mini' and t.name.startswith('check.') and t.parent.parent.parent==base
        assert t.parent.parent.name.startswith('mini_run.')
        return t.parent,t,{'fresh_mini':rows[0].split()[0]}
    t=Path(next(s for s in rows if s.startswith('fresh workspace ')).split()[-1])
    assert t.parent==base and t.name.startswith('replay.'+mode+'.')
    assert rows[-1]==mode+' PASS in '+str(t)
    labels={s[2:]:rows[j-1].split()[0] for j,s in enumerate(rows) if s.startswith('> ')}
    for label,start in labels.items():
        assert datetime.fromisoformat(start).tzinfo and (release/'logs'/('detail-'+mode)/label).is_file(),(mode,label)
    return t,t/'data',labels
def index(source=False):
    groups=records()
    assert {f.name for f in (release/'data').iterdir()}==set(groups),set(groups)^{f.name for f in (release/'data').iterdir()}
    maps={};matched=set();result=io.StringIO()
    print('output','mode','step','start_UTC+8','sha256','matching_cert_files',sep='\t',file=result)
    for x,(mode,label,names) in sorted(groups.items()):
        if mode not in maps:maps[mode]=readlog(mode)
        t,data,labels=maps[mode]
        start=labels[label]
        path=release/'data'/x
        sources=deps(names)
        if source:
            assert release==base/'release' and t.resolve()==t and data.resolve()==data
            assert path.read_bytes()==(data/x).read_bytes(),('wrong output',mode,x)
            assert (data/x).stat().st_mtime>=datetime.fromisoformat(start).timestamp(),('predates step',x,start)
            for s in sources:
                assert (release/'cert'/s).read_bytes()==(t/'cert'/s).read_bytes(),('source mismatch',x,s)
            if mode!='MINI':
                for s in ['build.sh','bootstrap.py']:
                    assert (release/s).read_bytes()==(t/s).read_bytes()
                assert (t/'logs'/label).read_bytes()==(release/'logs'/('detail-'+mode)/label).read_bytes()
        matched.update(sources)
        print(x,mode,label,start,digest(path),','.join(sources),sep='\t',file=result)
    missing={f.name for f in (release/'cert').iterdir() if f.is_file()}-matched-{'receipts.py'}
    assert not missing,missing
    print(len(groups),'outputs,',len(maps),'runs incl. MINI,',len(matched),'certificate source assets')
    return result.getvalue()
def strict_json(raw):
    def pairs(seq):
        out=dict(seq)
        if len(out)!=len(seq):raise ValueError('duplicate key')
        return out
    def no(x):raise ValueError('float or constant')
    stack=[json.loads(raw,object_pairs_hook=pairs,parse_float=no,parse_constant=no)]
    cnt=Counter()
    while stack:
        v=stack.pop()
        if type(v)==dict:stack.extend(v.values())
        elif type(v)==list:stack.extend(v)
        elif type(v) in (int,str,type(None)):cnt[type(v).__name__]+=1
        else:raise ValueError('not an exact integer, string, or null')
    return cnt
def validate_inputs():
    nulls={'asy_residues.json':1,'coll_real.json':14,'kite_real.json':47,'repeated_mass.json':2}
    files=[*sorted((release/'data').glob('*.json')),release/'cert'/'diagram88.json']
    totals=Counter()
    for f in files:
        c=strict_json(f.read_bytes())
        assert c['NoneType']==nulls.get(f.name,0),f
        totals.update(c)
    assert dict(totals)==dict(int=361515,str=102,NoneType=64)
    for bad in ('[true]','[false]','{"a":5,"a":6}','[0.5]','[1e3]','[NaN]','[Infinity]','[-Infinity]'):
        try:strict_json(bad)
        except ValueError:pass
        else:raise AssertionError('invalid input accepted')
    print('strict JSON:',len(files),'files,',dict(totals),'eight corrupt inputs rejected')
def check_bundles():
    counts={'no88_mini':18,'no88_asy79':11,'no88_real_points':7,'no88_square':14}
    for title,want in counts.items():
        prefix=Path(title) if title=='no88_mini' else Path('.')
        seen={}
        with tarfile.open(release/(title+'.tar.gz'),mode='r:gz') as tf:
            for info in tf.getmembers():
                name=Path(info.name).relative_to(prefix)
                assert not name.is_absolute() and '..' not in name.parts
                if info.isdir():continue
                assert info.isfile() and str(name) not in seen
                content=tf.extractfile(info).read()
                seen[str(name)]=content
        manifest=seen.pop('SHA256SUMS')
        expect={k:sha256(v).hexdigest() for k,v in seen.items()}
        assert len(seen)==want
        def compare(m):
            rows=[line.split('  ',1) for line in m.decode().splitlines()]
            assert len(rows)==len(expect)
            assert {f.removeprefix('./'):h for h,f in rows}==expect
        compare(manifest)
        try:compare(manifest.replace(b'  ',b'  INVALID/',1))
        except AssertionError:pass
        else:raise AssertionError('changed inner digest list accepted')
        for name,content in seen.items():assert content==(release/name).read_bytes(),name
        print('inner inventory',title,len(seen),'files and rejected changed path. Manifest',sha256(manifest).hexdigest())
def match(a,b):
    assert a==b,'changed index'
if __name__=='__main__':
    full=sys.argv[1:]==['--source']
    assert full or not sys.argv[1:]
    validate_inputs()
    check_bundles()
    text=index(full)
    file=release/'logs'/'outputs.tsv'
    if full and not file.exists():
        with file.open('x') as w:w.write(text)
    match(text,file.read_text())
    for broken in (text.replace('square.json','fake.json',1),text.rsplit('\n',2)[0]+'\n'):
        try:match(text,broken)
        except AssertionError:pass
        else:raise AssertionError('corrupt index accepted')
    print('PASS. Renamed output and truncated index rejected. Original workdir comparison:',full)
