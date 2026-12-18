"""Swap a proof expression for a prior proof while preserving its target type."""
import json,re
from pathlib import Path

def swap(src,dst,target,donor):
    names={0:''}
    given=None
    changed=None
    with Path(src).open('rb') as inp, Path(dst).open('wb') as out:
        for row,line in enumerate(inp,1):
            if b'"in":' in line:
                d=json.loads(line)
                e=d.get('str',d.get('num'))
                if e is not None:
                    p=names[e['pre']]
                    names[d['in']]=(p+'.' if p else '')+str(e.get('str',e.get('i')))
            if line.startswith(b'{"thm":'):
                th=json.loads(line)['thm']
                k=names[th['name']]
                if k==donor:
                    given=th
                if k==target:
                    if changed or not given or th['levelParams'] or given['levelParams']:
                        raise ValueError('expected a closed theorem with earlier closed donor')
                    if th['type']==given['type'] or th['value']==given['value']:
                        raise ValueError('identical expression or type')
                    old=th['value']
                    line,count=re.subn(rb'"value":'+str(old).encode()+rb'(?=[,}])',
                        b'"value":'+str(given['value']).encode(),line)
                    th['value']=given['value']
                    if count!=1 or json.loads(line)!={'thm':th}:
                        raise ValueError('mutation changed extra fields')
                    changed=dict(line=row,theorem=target,donor=donor,type=th['type'],
                                 original=old,substitute=given['value'])
            out.write(line)
    if not changed:
        raise ValueError('target not present')
    return changed
