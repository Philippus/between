---- MODULE Allen ----
\* Stateless checks of Interval/Relation over ALL integer endpoints (Z3).
\* Each invariant is checked at length 0: Init picks arbitrary valid intervals,
\* so "no violation" means the property holds for every such triple.
EXTENDS Integers, Table

VARIABLES
  \* @type: Int;
  a1,
  \* @type: Int;
  a2,
  \* @type: Int;
  b1,
  \* @type: Int;
  b2,
  \* @type: Int;
  c1,
  \* @type: Int;
  c2

\* @type: <<Int, Int>>;
A == <<a1, a2>>
\* @type: <<Int, Int>>;
B == <<b1, b2>>
\* @type: <<Int, Int>>;
C == <<c1, c2>>

Init ==
  /\ a1 \in Int /\ a2 \in Int /\ b1 \in Int /\ b2 \in Int /\ c1 \in Int /\ c2 \in Int
  /\ a1 < a2 /\ b1 < b2 /\ c1 < c2
Next == UNCHANGED <<a1, a2, b1, b2, c1, c2>>

\* Mirrors Interval.scala (t = this, s = argument; index 1 is `-`, index 2 is `+`)
\* @type: (<<Int, Int>>, <<Int, Int>>) => Bool;
LT(t, s) == t[2] < s[1]
\* @type: (<<Int, Int>>, <<Int, Int>>) => Bool;
M(t, s)  == t[2] = s[1]
\* @type: (<<Int, Int>>, <<Int, Int>>) => Bool;
O(t, s)  == t[1] < s[1] /\ t[2] > s[1] /\ t[2] < s[2]
\* @type: (<<Int, Int>>, <<Int, Int>>) => Bool;
S(t, s)  == t[1] = s[1] /\ t[2] < s[2]
\* @type: (<<Int, Int>>, <<Int, Int>>) => Bool;
D(t, s)  == t[1] > s[1] /\ t[2] < s[2]
\* @type: (<<Int, Int>>, <<Int, Int>>) => Bool;
F(t, s)  == t[1] > s[1] /\ t[2] = s[2]

\* @type: (Str, <<Int, Int>>, <<Int, Int>>) => Bool;
Holds(r, t, s) ==
  CASE r = "lt" -> LT(t, s)
    [] r = "m"  -> M(t, s)
    [] r = "o"  -> O(t, s)
    [] r = "fi" -> F(s, t)
    [] r = "di" -> D(s, t)
    [] r = "s"  -> S(t, s)
    [] r = "eq" -> t[1] = s[1] /\ t[2] = s[2]
    [] r = "si" -> S(s, t)
    [] r = "d"  -> D(t, s)
    [] r = "f"  -> F(t, s)
    [] r = "oi" -> O(s, t)
    [] r = "mi" -> M(s, t)
    [] r = "gt" -> LT(s, t)

\* @type: Str => Str;
Inverse(r) ==
  CASE r = "lt" -> "gt" [] r = "m" -> "mi" [] r = "o" -> "oi" [] r = "fi" -> "f"
    [] r = "di" -> "d" [] r = "s" -> "si" [] r = "eq" -> "eq" [] r = "si" -> "s"
    [] r = "d" -> "di" [] r = "f" -> "fi" [] r = "oi" -> "o" [] r = "mi" -> "m"
    [] r = "gt" -> "lt"

\* 1. Exactly one of the 13 relations holds (findRelation's `.get` is safe, and unique)
ExactlyOne == \E r \in Rels: Holds(r, A, B) /\ \A q \in Rels: Holds(q, A, B) => q = r

\* 2. Declared inverse is the converse relation, and an involution
InverseOk == \A r \in Rels:
  Holds(r, A, B) <=> Holds(Inverse(r), B, A)
InverseInvolutive == \A r \in Rels: Inverse(Inverse(r)) = r

\* 3. transitivityTable is sound: if r1(A,B) and r2(B,C), the actual relation of (A,C)
\*    is in Table(r1, r2)
TableSound == \A r1, r2 \in Rels:
  (Holds(r1, A, B) /\ Holds(r2, B, C)) =>
    \A r \in Rels: Holds(r, A, C) => r \in Table(r1, r2)

\* Table is total over 13 x 13 and only mentions real relations
TableTotal == \A r1, r2 \in Rels: Table(r1, r2) \subseteq Rels /\ Table(r1, r2) /= {}
====
