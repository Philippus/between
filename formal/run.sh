#!/bin/sh
# Regenerate the specs from Relation.scala, then run Apalache and Lean.
# Needs: APALACHE (path to apalache-mc, default ~/tools/apalache-0.63.0/apalache/bin/apalache-mc)
#        and `lake` on PATH (elan, Lean 4.19.0).
set -eu
cd "$(dirname "$0")"
APALACHE="${APALACHE:-$HOME/tools/apalache-0.63.0/apalache/bin/apalache-mc}"
python3 -I gen.py
(cd apalache && "$APALACHE" check --length=0 --init=Init --next=Next \
  --inv=ExactlyOne,InverseOk,InverseInvolutive,TableSound,TableTotal Allen.tla)
(cd apalache && "$APALACHE" check --length=0 --init=Init --next=Next \
  --inv=OpsValid,SpanLeast,GapOk,InterOk,UnionOk,MinusOk,ChopOk AllenOps.tla)
(cd apalache && "$APALACHE" check --length=0 --init=InitPts --next=Next \
  --inv=EnclosesOk,PointPos,WithOk,ClampOk AllenPoints.tla)
(cd apalache && "$APALACHE" check --length=0 --init=Init --next=Next \
  --inv=M1,M2,BetweenOk,ML1,ML2,ML3,M3,M4,M5 AllenAxioms.tla)
(cd lean && lake build)
