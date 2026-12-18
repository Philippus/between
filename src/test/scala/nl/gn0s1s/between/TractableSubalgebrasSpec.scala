package nl.gn0s1s.between

import org.scalacheck.{Gen, Prop, Properties}
import org.scalacheck.Prop.*

/** The 18 maximal tractable subalgebras of Allen's algebra (Table III of Krokhin, Jeavons and Jonsson, "Reasoning about
  * temporal relations: The tractable subalgebras of Allen's interval algebra", J. ACM 50(5), 2003), as listed with
  * their sizes on https://thomasalspaugh.org/pub/fnd/allen.html.
  *
  * A relation is a set of basic relations, held as a bit mask. Each subalgebra must have the stated size and be closed
  * under converse, intersection and composition. The composition is built from `Relation.transitivityTable`. The
  * closure checks do not catch every wrong table entry; `TransitivityTableSpec` and the Lean `table_match` guard the
  * table.
  */
object TractableSubalgebrasSpec extends Properties("Tractable subalgebras") {
  private val basic: Vector[Relation] = Vector(`<`, m, o, fi, di, s, is, si, d, f, oi, mi, `>`)
  private val count                   = 1 << basic.size

  private def bit(r: Relation): Int             = 1 << basic.indexOf(r)
  private def mask(rs: Iterable[Relation]): Int = rs.foldLeft(0)((acc, r) => acc | bit(r))
  private def members(a: Int): Set[Relation]    = basic.filter(r => (a & bit(r)) != 0).toSet
  private def converse(a: Int): Int             = mask(members(a).map(_.inverse))
  private def contains(a: Int, b: Int): Boolean = (a & b) == b
  private def touches(a: Int, b: Int): Boolean  = (a & b) != 0

  private val entry: Array[Array[Int]] =
    Array.tabulate(basic.size, basic.size)((i, j) => mask(Relation.transitivityTable((basic(i), basic(j)))))

  /** `rows(x)(b)` is the union of `table(x, y)` over the members `y` of `b`. */
  private val rows: Array[Array[Int]] = Array.tabulate(basic.size, count) { (x, b) =>
    basic.indices.filter(y => (b >> y & 1) == 1).foldLeft(0)((acc, y) => acc | entry(x)(y))
  }

  private def compose(a: Int, b: Int): Int =
    basic.indices.filter(x => (a >> x & 1) == 1).foldLeft(0)((acc, x) => acc | rows(x)(b))

  property("the bit mask composition agrees with Relation.constraints") =
    forAll(Gen.choose(0, count - 1), Gen.choose(0, count - 1)) { (a, b) =>
      compose(a, b) == mask(Relation.constraints(members(a), members(b)))
    }

  /** `trigger` ⇒ `implied`, and the same for the converses: Table III writes both as one rule with `±1`. */
  private def rule(trigger: Set[Relation], implied: Set[Relation]): Int => Boolean = {
    val (t, i)   = (mask(trigger), mask(implied))
    val (tc, ic) = (converse(t), converse(i))
    r => (!touches(r, t) || contains(r, i)) && (!touches(r, tc) || contains(r, ic))
  }

  /** `r` meets both triggers ⇒ `implied`, and the same for the converses. */
  private def rule2(t1: Set[Relation], t2: Set[Relation], implied: Set[Relation]): Int => Boolean = {
    val (a, b, i)    = (mask(t1), mask(t2), mask(implied))
    val (ac, bc, ic) = (converse(a), converse(b), converse(i))
    r =>
      (!(touches(r, a) && touches(r, b)) || contains(r, i)) && (!(touches(r, ac) && touches(r, bc)) || contains(r, ic))
  }

  /** `r` meets `trigger` and is not inside it ⇒ `implied`, and the same for the converses. */
  private def ruleOutside(trigger: Set[Relation], implied: Set[Relation]): Int => Boolean = {
    val (t, i)   = (mask(trigger), mask(implied))
    val (tc, ic) = (converse(t), converse(i))
    r =>
      (!(touches(r, t) && (r & ~t) != 0) || contains(r, i)) && (!(touches(r, tc) && (r & ~tc) != 0) || contains(r, ic))
  }

  private val pmodFi: Set[Relation] = Set(`<`, m, o, di, fi)
  private val pmods: Set[Relation]  = Set(`<`, m, o, d, s)

  private val subalgebras: Seq[(String, Int => Boolean, Int)] = Seq(
    ("Sp", rule(pmodFi, Set(`<`)), 2312),
    ("Sd", rule(pmodFi, Set(di)), 2312),
    ("So", rule(pmodFi, Set(o)), 2312),
    ("A1", rule(pmodFi, Set(si)), 2178),
    ("A2", rule(pmodFi, Set(s)), 2178),
    ("A3", rule(Set(`<`, m, o, d, f), Set(s)), 2178),
    ("A4", rule(Set(`<`, m, o, d, fi), Set(s)), 2178),
    ("Ep", rule(pmods, Set(`<`)), 2312),
    ("Ed", rule(pmods, Set(d)), 2312),
    ("Eo", rule(pmods, Set(o)), 2312),
    ("B1", rule(pmods, Set(fi)), 2178),
    ("B2", rule(pmods, Set(f)), 2178),
    ("B3", rule(Set(`<`, m, o, di, si), Set(fi)), 2178),
    ("B4", rule(Set(`<`, m, o, di, s), Set(fi)), 2178),
    (
      "S*",
      r => rule(pmodFi, Set(fi))(r) && (!touches(r, mask(Set(s, si))) || contains(r, bit(is))),
      1445
    ),
    (
      "E*",
      r => rule(pmods, Set(s))(r) && (!touches(r, mask(Set(f, fi))) || contains(r, bit(is))),
      1445
    ),
    (
      "H",
      r =>
        rule2(Set(o, s), Set(oi, f), Set(d))(r) &&
          rule2(Set(d, s), Set(di, fi), Set(o))(r) &&
          ruleOutside(Set(`<`, m), Set(o))(r),
      868
    ),
    ("A≡", r => r == 0 || contains(r, bit(is)), 4097)
  )

  for ((name, isMember, size) <- subalgebras) {
    lazy val all    = (0 until count).filter(isMember)
    lazy val lookup = Array.tabulate(count)(isMember)

    property(s"$name has $size relations") = Prop.delay(all.size == size)

    property(s"$name is closed under converse") = Prop.delay(all.forall(a => lookup(converse(a))))

    property(s"$name is closed under intersection") = Prop.delay(all.forall(a => all.forall(b => lookup(a & b))))

    property(s"$name is closed under composition") =
      Prop.delay(all.forall(a => all.forall(b => lookup(compose(a, b)))))
  }

  private val memberSets: Seq[(String, Set[Int])] =
    subalgebras.map { case (name, isMember, _) => name -> (0 until count).filter(isMember).toSet }

  property("no subalgebra is contained in another") = Prop.delay(
    (for { (a, x) <- memberSets; (b, y) <- memberSets if a != b } yield x.subsetOf(y)).forall(!_)
  )

  /** Theorem 2.3: a relation outside all 18 subalgebras is NP-complete on its own. The paper counts 667 of them. */
  property("667 relations lie outside all 18 subalgebras") = Prop.delay(
    (0 until count).count(a => !memberSets.exists(_._2.contains(a))) == 667
  )

  /** The proof of Theorem 3.5 relies on this. */
  property("H is the only subalgebra containing (m)") =
    Prop.delay(memberSets.collect { case (name, x) if x.contains(bit(m)) => name } == Seq("H"))

  property("the bit mask composition agrees with Relation.constraints for every basic relation and every relation") =
    Prop.delay(basic.forall { x =>
      (0 until count).forall { a =>
        compose(bit(x), a) == mask(Relation.constraints(Set(x), members(a))) &&
        compose(a, bit(x)) == mask(Relation.constraints(members(a), Set(x)))
      }
    })

  /** Alspaugh: `H` is the only subalgebra containing all 13 basic relations. */
  property("H is the only subalgebra containing all 13 basic relations") =
    Prop.delay(memberSets.collect { case (name, x) if basic.forall(r => x.contains(bit(r))) => name } == Seq("H"))

  /** Krokhin et al., p. 598: `A-SAT({r})` is NP-complete iff `r ∩ r⁻¹ = (m mi)`, or `r ∩ r⁻¹ = ∅` and neither `r` nor
    * `r⁻¹` is contained in one of four relations. It is independent of the 18 definitions above.
    */
  property("the single relations outside all 18 subalgebras are the NP-complete ones of the paper") = Prop.delay {
    val four                        = List(
      Set[Relation](`<`, m, o, di, s, fi),
      Set[Relation](`<`, m, o, di, si, fi),
      Set[Relation](`<`, m, o, d, s, f),
      Set[Relation](`<`, m, o, d, s, fi)
    ).map(mask)
    def npComplete(r: Int): Boolean = {
      val both = r & converse(r)
      both == mask(Set(m, mi)) ||
      (both == 0 && !four.exists(q => contains(q, r) || contains(q, converse(r))))
    }
    val outside                     = (0 until count).filter(a => !memberSets.exists(_._2.contains(a)))
    outside == (0 until count).filter(npComplete)
  }
}
