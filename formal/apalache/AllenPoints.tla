---- MODULE AllenPoints ----
\* Point operations of Interval.scala (after/before/contains/with-/with+/clamp/encloses),
\* checked over ALL integer endpoints. p is c1 and a second point q is c2, with no order assumed between them.
EXTENDS Integers, AllenOps

\* Like Allen.Init, but c1 and c2 are arbitrary integers, not the endpoints of an interval.
InitPts ==
  /\ a1 \in Int /\ a2 \in Int /\ b1 \in Int /\ b2 \in Int /\ c1 \in Int /\ c2 \in Int
  /\ a1 < a2 /\ b1 < b2

\* @type: Int;
P == c1
\* @type: Int;
Q == c2

\* @type: (<<Int, Int>>, Int) => Bool;
AfterPt(t, p) == p < t[1]
\* @type: (<<Int, Int>>, Int) => Bool;
BeforePt(t, p) == t[2] < p
\* @type: (<<Int, Int>>, Int) => Bool;
ContainsPt(t, p) == t[1] <= p /\ t[2] >= p

\* @type: (<<Int, Int>>, Int) => Set(<<Int, Int>>);
WithMinus(t, p) == Mk(p, t[2])
\* @type: (<<Int, Int>>, Int) => Set(<<Int, Int>>);
WithPlus(t, p) == Mk(t[1], p)

\* @type: (<<Int, Int>>, Int) => Int;
Clamp(t, p) == IF p < t[1] THEN t[1] ELSE IF p > t[2] THEN t[2] ELSE p

\* @type: (<<Int, Int>>, <<Int, Int>>) => Bool;
Encloses(t, s) == D(s, t) \/ Eq(t, s) \/ S(s, t) \/ F(s, t)

\* @type: Int => Int;
Abs(x) == IF x < 0 THEN -x ELSE x

EnclosesOk == Encloses(A, B) <=> Encl(B, A)

\* exactly one of before / contains / after; after and before mean "for every point"
PointPos ==
  /\ (BeforePt(A, P) /\ ~ContainsPt(A, P) /\ ~AfterPt(A, P))
     \/ (~BeforePt(A, P) /\ ContainsPt(A, P) /\ ~AfterPt(A, P))
     \/ (~BeforePt(A, P) /\ ~ContainsPt(A, P) /\ AfterPt(A, P))
  /\ ContainsPt(A, Q) => (AfterPt(A, P) => P < Q)
  /\ ContainsPt(A, Q) => (BeforePt(A, P) => Q < P)
  /\ (\A x \in {A[1], A[2]}: ContainsPt(A, x) => P < x) => AfterPt(A, P)
  /\ (\A x \in {A[1], A[2]}: ContainsPt(A, x) => x < P) => BeforePt(A, P)

WithOk ==
  /\ (WithMinus(A, P) /= {}) <=> (P < A[2])
  /\ (WithPlus(A, P) /= {}) <=> (A[1] < P)
  /\ \A r \in WithMinus(A, P): r[1] = P /\ r[2] = A[2]
  /\ \A r \in WithPlus(A, P): r[1] = A[1] /\ r[2] = P
  /\ WithMinus(A, A[1]) = {A}
  /\ WithPlus(A, A[2]) = {A}

ClampOk ==
  /\ ContainsPt(A, Clamp(A, P))
  /\ (Clamp(A, P) = P) <=> ContainsPt(A, P)
  /\ Clamp(A, Clamp(A, P)) = Clamp(A, P)
  /\ P <= Q => Clamp(A, P) <= Clamp(A, Q)
  /\ ContainsPt(A, Q) => Abs(Clamp(A, P) - P) <= Abs(Q - P)
====
