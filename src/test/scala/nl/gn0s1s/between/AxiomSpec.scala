package nl.gn0s1s.between

import org.scalacheck.*
import org.scalacheck.Prop.*

import java.time.Instant
import scala.math.Ordering.Implicits.*

/** Spec for axioms in "Moments and Points in an Interval-Based Temporal Logic"
  */
object AxiomSpec extends Properties("Axiom") {
  def genM1 =
    for {
      p <- Gen.choose(Instant.MIN, Instant.MAX)
      q <- Gen.choose(p, Instant.MAX) if p < q
      r <- Gen.choose(q, Instant.MAX) if q < r
      s <- Gen.choose(q, Instant.MAX) if q < s
      t <- Gen.choose(Instant.MIN, q) if t < q
    } yield (
      Interval[Instant](p, q).get, // i
      Interval[Instant](q, r).get, // j
      Interval[Instant](q, s).get, // k
      Interval[Instant](t, q).get  // l
    )

  property("M1: if two periods both meet a third, then any period met by one must also be met by the other.") =
    forAll(genM1) { case (i, j, k, l) =>
      (i.meets(j) && i.meets(k) && l.meets(j)) ==> l.meets(k)
    }

  def genM2 =
    for {
      p <- Gen.choose(Instant.MIN, Instant.MAX)
      q <- Gen.choose(p, Instant.MAX) if p < q
      r <- Gen.choose(q, Instant.MAX) if q < r
      s <- Gen.choose(Instant.MIN, q) if s < q
      t <- Gen.choose(s, Instant.MAX) if s < t
      u <- Gen.choose(t, Instant.MAX) if t < u
    } yield (
      Interval[Instant](p, q).get, // i
      Interval[Instant](q, r).get, // j
      Interval[Instant](s, t).get, // k
      Interval[Instant](t, u).get  // l
    )

  property(
    "M2: if period i meets j and period k meets l, then exactly one of the following holds: 1) i meets l; 2) there is an m such that i meets m and m meets l; 3) there is an n such that k meets n and n meets j"
  ) = forAll(genM2) { case (i, j, k, l) =>
    val m = if (i < l) i.gap(l) else None // i:m:l
    val n = if (k < j) k.gap(j) else None // k:n:j
    (i.meets(j) && k.meets(l)) ==>
      (i.meets(l) || m.isDefined || n.isDefined) &&
      !(i.meets(l) && m.isDefined) &&
      !(i.meets(l) && n.isDefined) &&
      !(m.isDefined && n.isDefined)
  }

  def genML1 = for {
    p <- Gen.choose(Instant.MIN, Instant.MAX)
    q <- Gen.choose(p, Instant.MAX) if p < q
  } yield Interval[Instant](p, q).get // i

  property("ML1: an interval cannot meet itself") = forAll(genML1) { i =>
    !i.meets(i)
  }

  def genML2 =
    for {
      p <- Gen.choose(Instant.MIN, Instant.MAX)
      q <- Gen.choose(p, Instant.MAX) if p < q
      r <- Gen.choose(q, Instant.MAX) if q < r
    } yield (
      Interval[Instant](p, q).get, // i
      Interval[Instant](q, r).get  // j
    )

  property("ML2: if i meets j then j does not meet i") = forAll(genML2) { case (i, j) =>
    i.meets(j) ==> !j.meets(i)
  }

  def genML3 =
    for {
      p <- Gen.choose(Instant.MIN, Instant.MAX)
      q <- Gen.choose(p, Instant.MAX) if p < q
      r <- Gen.choose(q, Instant.MAX) if q < r
    } yield (
      Interval[Instant](p, q).get, // i
      Interval[Instant](q, r).get  // m
    )

  property("ML3: there is no period m such that i:m:i,") = forAll(genML3) { case (i, m) =>
    !(i.meets(m) && m.meets(i))
  }

  def genM3 =
    for {
      p <- Gen.choose(Instant.MIN, Instant.MAX)
      q <- Gen.choose(p, Instant.MAX) if p < q
      r <- Gen.choose(Instant.MIN, p) if r < p
      s <- Gen.choose(q, Instant.MAX) if q < s
    } yield (
      Interval[Instant](p, q).get, // i
      r,                           // startOfJ
      s                            // endOfK
    )

  property("M3: time does not start or stop") = forAll(genM3) { case (i, startOfJ, endOfK) =>
    val j = Interval(startOfJ, i.`-`).get
    val k = Interval(i.`+`, endOfK).get
    j.meets(i) && i.meets(k)
  }

  def genM4 =
    for {
      p <- Gen.choose(Instant.MIN, Instant.MAX)
      q <- Gen.choose(p, Instant.MAX) if p < q
      r <- Gen.choose(q, Instant.MAX) if q < r
      s <- Gen.choose(Instant.MIN, p) if s < p
      t <- Gen.choose(r, Instant.MAX) if r < t
    } yield (
      Interval[Instant](p, q).get, // i
      Interval[Instant](q, r).get, // j
      s,                           // startOfM
      t                            // endOfN
    )

  property("M4: if two meets are separated by intervals, then this sequence is a longer interval") = forAll(genM4) {
    case (i, j, startOfM, endOfN) =>
      val m = Interval(startOfM, i.`-`).get
      val n = Interval(j.`+`, endOfN).get
      val k = Interval(m.`+`, n.`-`).get
      (m.meets(i) && i.meets(j) && j.meets(n)) &&
      (m.meets(k) && k.meets(n))
  }

  // k is the same period as j (so that i:k:l holds), a near miss that meets i or l but not both, or an arbitrary period.
  // If both meets hold, k = [q, r] is forced, so the axiom is only falsifiable if the near misses are generated.
  def genM5 =
    for {
      p      <- Gen.choose(Instant.MIN, Instant.MAX)
      q      <- Gen.choose(p, Instant.MAX) if p < q
      r      <- Gen.choose(q, Instant.MAX) if q < r
      s      <- Gen.choose(r, Instant.MAX) if r < s
      u      <- Gen.choose(Instant.MIN, Instant.MAX)
      v      <- Gen.choose(u, Instant.MAX) if u < v
      rEarly <- Gen.choose(q, Instant.MAX) if q < rEarly && rEarly != r
      qLate  <- Gen.choose(Instant.MIN, r) if qLate < r && qLate != q
      k      <- Gen.oneOf(
                  Interval[Instant](q, r).get,
                  Interval[Instant](q, rEarly).get,
                  Interval[Instant](qLate, r).get,
                  Interval[Instant](u, v).get
                )
    } yield (
      Interval[Instant](p, q).get, // i
      Interval[Instant](q, r).get, // j
      Interval[Instant](r, s).get, // l
      k
    )

  private def m5Premise(i: Interval[Instant], j: Interval[Instant], l: Interval[Instant], k: Interval[Instant]) =
    (i.meets(j) && j.meets(l)) && (i.meets(k) && k.meets(l))

  // Allen's M5 is an implication: j == k does not imply that i:j:l holds, so it must not be tested as an equivalence.
  property("M5: There is only one time period between any two meeting-places.") = forAll(genM5) { case (i, j, l, k) =>
    !m5Premise(i, j, l, k) || j.sameAs(k)
  }

  property("M5: the generator exercises a true premise and both near misses") = forAll(Gen.listOfN(100, genM5)) {
    cases =>
      cases.exists { case (i, j, l, k) => m5Premise(i, j, l, k) } &&
      cases.exists { case (i, _, l, k) => i.meets(k) && !k.meets(l) } &&
      cases.exists { case (i, _, l, k) => !i.meets(k) && k.meets(l) }
  }

  property("M4.1: i:j implies m:i+j:n") = forAll(genM4) { case (i, j, startOfM, endOfN) =>
    val m  = Interval(startOfM, i.`-`).get
    val n  = Interval(j.`+`, endOfN).get
    val ij = i.union(j).get
    (m.meets(i) && i.meets(j) && j.meets(n)) &&
    (m.meets(ij) && ij.meets(n))
  }
}
