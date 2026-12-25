"""Verify or print the standalone Lean proof from the audited source files."""
from pathlib import Path
import sys
sys.dont_write_bytecode=True
HERE=Path(__file__).resolve().parent
PROJECT=HERE.parent/'paquete'
sys.path.insert(0,str(PROJECT))
import verify as v

PIN='1fd47f616a41272d89d868dcfbe9d55d1db04de0cf54b4a619f951b238a544fd'
FIRST="""/-
Erdős #278. Maximum coverage, attaining residues and the known minimum.
Standalone review file for Lean and Mathlib v4.34.1.
Only Mathlib modules are imported. The last section checks both statement
types, the answer and the witness by definitional equality.

Assembled by demo/compact.py from the eleven core modules in the local
review package and the corresponding excerpt of the statement comparison.
The project and manuscript acknowledge earlier work of J. Rusakiewicz.
OpenAI Codex (GPT-6) developed this proof in the individual research session.
Formal Conjectures definitions and statements are adapted as marked.
See paquete/NOTICE and paquete/spec/LICENSE.apache-2.0 for attribution.
-/
"""

def build():
    v.check(v.inputs()==PIN,'unexpected input manifest')
    src=PROJECT/'lean'
    ordered=[]
    imports=[]
    bodies=[]
    def visit(name):
        if name in ordered:
            return
        v.check(name in v.bridge.CORE,'unexpected internal module')
        rows=[]
        for line in (src/'Frontier'/(name+'.lean')).read_text().splitlines(keepends=True):
            if line.startswith('import Frontier.'):
                visit(line.strip().split('.',1)[1])
            elif line.startswith('import Mathlib.'):
                if line not in imports:
                    imports.append(line)
            else:
                v.check(not line.startswith('import '),'foreign module')
                rows.append(line)
        ordered.append(name)
        bodies.append('-- Frontier.'+name+'\n'+''.join(rows).strip()+'\n')
    visit('Minimum')
    v.check(sorted(ordered)==sorted(v.bridge.CORE) and len(ordered)==11,'module set')
    consumer=(src/'Interface.lean').read_text()
    v.check(consumer==v.bridge.generate(),'formal statement consumer drift')
    subset,sep,_=consumer.partition('\ntheorem bag_maximum ')
    v.check(sep and 'theorem labels ' in subset,'comparison cannot be delimited')
    excerpt=''.join(line for line in subset.splitlines(keepends=True)
                    if not line.startswith('import Frontier.'))
    bodies.append('-- Interface, excerpt for the two questions\n'+excerpt.strip()+'\n\nend FCQuestion\n')
    names=['Frontier.certificate','Erdos278.erdos_278.parts.i.answer',
           'Erdos278.residues','Erdos278.residues_reduced',v.controls.WITNESS,
           *v.controls.PRINCIPAL,'FCQuestion.candidate_maximum','FCQuestion.candidate_minimum',
           'FCQuestion.formula','FCQuestion.labels']
    tail=''.join('#print axioms '+n+'\n' for n in names)
    s=FIRST+''.join(imports)+'\nset_option autoImplicit false\nset_option relaxedAutoImplicit false\n\n'
    return s+'\n'.join(bodies)+'\n'+tail

if __name__=='__main__':
    data=build().encode()
    if sys.argv[1:]==['--emit']:
        sys.stdout.buffer.write(data)
    elif len(sys.argv)==1:
        proof=HERE/'Proof278.lean'
        v.check(proof.read_bytes()==data,'standalone source disagrees with audited inputs')
        print('Standalone source matches all eleven modules and the comparison excerpt.')
        print(v.sha(proof),proof.name)
    else:
        raise SystemExit('usage: compact.py [--emit]')
