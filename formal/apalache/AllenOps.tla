---- MODULE AllenOps ----
\* Set operations of Interval.scala, checked over ALL integer endpoints.
\* Option[Interval] is modeled as a set of at most one tuple. The third interval C plays the
\* role of an arbitrary `x`, so "for every x" properties are checked for every integer C.
EXTENDS Integers, Allen

\* @type: (Int, Int) => Int;
Min(x, y) == IF x < y THEN x ELSE y
\* @type: (Int, Int) => Int;
Max(x, y) == IF x > y THEN x ELSE y

\* Interval.apply, the smart constructor
\* @type: (Int, Int) => Set(<<Int, Int>>);
Mk(lo, hi) == IF lo < hi THEN {<<lo, hi>>} ELSE {}

\* @type: (<<Int, Int>>, <<Int, Int>>) => Bool;
Eq(t, s) == t[1] = s[1] /\ t[2] = s[2]
\* @type: (<<Int, Int>>, <<Int, Int>>) => Bool;
Abuts(t, s) == M(t, s) \/ M(s, t)
\* @type: (<<Int, Int>>, <<Int, Int>>) => Bool;
Encl(t, s) == D(t, s) \/ Eq(t, s) \/ S(t, s) \/ F(t, s)

\* @type: (<<Int, Int>>, <<Int, Int>>) => Set(<<Int, Int>>);
Gap(t, s) ==
  IF LT(t, s) \/ LT(s, t) THEN Mk(Min(t[2], s[2]), Max(t[1], s[1])) ELSE {}

\* @type: (<<Int, Int>>, <<Int, Int>>) => Set(<<Int, Int>>);
Inter(t, s) ==
  IF ~(LT(t, s) \/ Abuts(t, s) \/ LT(s, t)) THEN Mk(Max(t[1], s[1]), Min(t[2], s[2])) ELSE {}

\* @type: (<<Int, Int>>, <<Int, Int>>) => <<Int, Int>>;
Span(t, s) == <<Min(t[1], s[1]), Max(t[2], s[2])>>

\* @type: (<<Int, Int>>, <<Int, Int>>) => Set(<<Int, Int>>);
Union(t, s) ==
  IF ~(LT(t, s) \/ LT(s, t)) THEN Mk(Min(t[1], s[1]), Max(t[2], s[2])) ELSE {}

\* new Interval(..) bypasses Mk, so OpsValid below checks these pieces are valid
\* @type: (<<Int, Int>>, <<Int, Int>>) => Set(<<Int, Int>>);
Minus(t, s) ==
  IF Encl(t, s) THEN {}
  ELSE IF O(t, s) \/ F(s, t) THEN {<<t[1], s[1]>>}
  ELSE IF O(s, t) \/ S(s, t) THEN {<<s[2], t[2]>>}
  ELSE IF D(s, t) THEN {<<t[1], s[1]>>, <<s[2], t[2]>>}
  ELSE {t}

\* @type: (<<Int, Int>>, Int) => Set(<<<<Int, Int>>, <<Int, Int>>>>);
Chop(t, p) == IF t[1] < p /\ t[2] > p THEN {<<<<t[1], p>>, <<p, t[2]>>>>} ELSE {}

\* Every interval built with `new Interval` (span, minus) has lo < hi.
OpsValid ==
  /\ Span(A, B)[1] < Span(A, B)[2]
  /\ \A i \in Minus(A, B): i[1] < i[2]

SpanLeast ==
  /\ Encl(A, Span(A, B)) /\ Encl(B, Span(A, B))
  /\ (Encl(A, C) /\ Encl(B, C)) => Encl(Span(A, B), C)

GapOk ==
  /\ (Gap(A, B) /= {}) <=> (LT(A, B) \/ LT(B, A))
  /\ \A g \in Gap(A, B): Abuts(g, A) /\ Abuts(g, B)
  /\ LT(A, B) => Gap(A, B) = {<<A[2], B[1]>>}
  /\ LT(B, A) => Gap(A, B) = {<<B[2], A[1]>>}

\* Intersection is the greatest common sub-interval, and exists iff one does
InterOk ==
  /\ \A i \in Inter(A, B): Encl(i, A) /\ Encl(i, B)
  /\ (Encl(C, A) /\ Encl(C, B)) => (Inter(A, B) /= {} /\ \A i \in Inter(A, B): Encl(C, i))

UnionOk ==
  /\ (Union(A, B) /= {}) <=> ~(LT(A, B) \/ LT(B, A))
  /\ Union(A, B) /= {} => Union(A, B) = {Span(A, B)}

MinusOk ==
  /\ \A p \in Minus(A, B): Encl(p, A)
  /\ \A p \in Minus(A, B): p[2] <= B[1] \/ B[2] <= p[1]
  /\ \A p, q \in Minus(A, B): p /= q => (p[2] <= q[1] \/ q[2] <= p[1])
  /\ (Encl(C, A) /\ (C[2] <= B[1] \/ B[2] <= C[1])) => \E p \in Minus(A, B): Encl(C, p)
  /\ (Minus(A, B) = {}) <=> Encl(A, B)

\* C's lower endpoint serves as the chop point
ChopOk ==
  /\ (Chop(A, c1) /= {}) <=> (A[1] < c1 /\ c1 < A[2])
  /\ \A lr \in Chop(A, c1):
       lr[1][1] = A[1] /\ lr[1][2] = c1 /\ lr[2][1] = c1 /\ lr[2][2] = A[2] /\ M(lr[1], lr[2])
====
