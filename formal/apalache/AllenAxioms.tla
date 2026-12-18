---- MODULE AllenAxioms ----
\* The Meets axioms of Allen and Hayes as tested in AxiomSpec.scala, over ALL integer endpoints.
\* i, j, k, l are arbitrary valid intervals; m is an arbitrary fifth one, standing for "there is an m".
EXTENDS Integers

VARIABLES
  \* @type: Int;
  i1,
  \* @type: Int;
  i2,
  \* @type: Int;
  j1,
  \* @type: Int;
  j2,
  \* @type: Int;
  k1,
  \* @type: Int;
  k2,
  \* @type: Int;
  l1,
  \* @type: Int;
  l2,
  \* @type: Int;
  m1,
  \* @type: Int;
  m2

\* @type: <<Int, Int>>;
I == <<i1, i2>>
\* @type: <<Int, Int>>;
J == <<j1, j2>>
\* @type: <<Int, Int>>;
K == <<k1, k2>>
\* @type: <<Int, Int>>;
L == <<l1, l2>>
\* @type: <<Int, Int>>;
M == <<m1, m2>>

Init ==
  /\ i1 \in Int /\ i2 \in Int /\ j1 \in Int /\ j2 \in Int /\ k1 \in Int /\ k2 \in Int
  /\ l1 \in Int /\ l2 \in Int /\ m1 \in Int /\ m2 \in Int
  /\ i1 < i2 /\ j1 < j2 /\ k1 < k2 /\ l1 < l2 /\ m1 < m2
Next == UNCHANGED <<i1, i2, j1, j2, k1, k2, l1, l2, m1, m2>>

\* @type: (<<Int, Int>>, <<Int, Int>>) => Bool;
Meets(t, s) == t[2] = s[1]
\* "there is an m with t : m : s" holds exactly when m = [t.hi, s.lo] is a valid interval
\* @type: (<<Int, Int>>, <<Int, Int>>) => Bool;
Between(t, s) == t[2] < s[1]

M1 == (Meets(I, J) /\ Meets(I, K) /\ Meets(L, J)) => Meets(L, K)

M2 == (Meets(I, J) /\ Meets(K, L)) =>
  \* exactly one of the three
  /\ (Meets(I, L) /\ ~Between(I, L) /\ ~Between(K, J))
     \/ (~Meets(I, L) /\ Between(I, L) /\ ~Between(K, J))
     \/ (~Meets(I, L) /\ ~Between(I, L) /\ Between(K, J))

\* any witness m really is between (soundness of `Between`), and the canonical one is valid
BetweenOk ==
  /\ (Meets(I, M) /\ Meets(M, L)) => Between(I, L)
  /\ Between(I, L) => (i2 < l1 /\ Meets(I, <<i2, l1>>) /\ Meets(<<i2, l1>>, L))

ML1 == ~Meets(I, I)
ML2 == Meets(I, J) => ~Meets(J, I)
ML3 == ~(Meets(I, M) /\ Meets(M, I))

\* M3: the predecessor [i1-1, i1] and successor [i2, i2+1] are valid and meet I
M3 ==
  /\ i1 - 1 < i1 /\ Meets(<<i1 - 1, i1>>, I)
  /\ i2 < i2 + 1 /\ Meets(I, <<i2, i2 + 1>>)

\* M4: for any m : i : j : n, the interval [m.hi, n.lo] is valid and sits between m and n
M4 == (Meets(M, I) /\ Meets(I, J) /\ Meets(J, L)) =>
  /\ M[2] < L[1]
  /\ Meets(M, <<M[2], L[1]>>) /\ Meets(<<M[2], L[1]>>, L)

\* M5: only one period between two meeting places
M5 == (Meets(I, J) /\ Meets(J, L) /\ Meets(I, K) /\ Meets(K, L)) => (j1 = k1 /\ j2 = k2)
====
