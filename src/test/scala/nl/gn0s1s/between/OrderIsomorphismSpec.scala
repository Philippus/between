package nl.gn0s1s.between

import org.scalacheck.Properties

/** `Interval[T]` must behave exactly like `Interval[Int]` on the ranks of its endpoints, for any `Ordering[T]`. It
  * catches code that compares endpoints with something other than the `Ordering`, such as `==`, which disagrees with
  * the ordering for `Double` (`-0.0`, `NaN`), `Float` and `java.math.BigDecimal`.
  */
object OrderIsomorphismSpec extends Properties("Order isomorphism") {

  /** Rank of each value: its index among the equivalence classes of the ordering, smallest first. */
  private def rankOf[T](values: List[T])(implicit ord: Ordering[T]): T => Int = {
    val sorted  = values.sorted(ord)
    val classes = sorted.foldLeft(List.empty[T]) {
      case (acc, v) if acc.headOption.exists(ord.equiv(_, v)) => acc
      case (acc, v)                                           => v :: acc
    }.reverse
    v => classes.indexWhere(ord.equiv(_, v))
  }

  private def check[T](values: List[T])(implicit ord: Ordering[T]): Boolean = {
    val rank = rankOf(values)
    val ivs  = for { a <- values; b <- values; i <- Interval[T](a, b) } yield i
    val iis  = for { a <- values.map(rank); b <- values.map(rank); i <- Interval[Int](a, b) } yield i

    def toInt(i: Interval[T]): Interval[Int] = Interval[Int](rank(i.`-`), rank(i.`+`)).get

    val pairs         = for { x <- ivs; y <- ivs } yield {
      val expected = Rows.pairRow(toInt(x), toInt(y))(identity)
      val actual   = scala.util.Try(Rows.pairRow(x, y)(rank)).toOption
      actual.contains(expected)
    }
    val points        = for { x <- ivs; p <- values } yield {
      val expected = Rows.pointRow(toInt(x), rank(p))(identity)
      val actual   = scala.util.Try(Rows.pointRow(x, p)(rank)).toOption
      actual.contains(expected)
    }
    val sameIntervals = ivs.size == iis.size && ivs.map(toInt).toSet == iis.toSet
    iis.nonEmpty && sameIntervals && pairs.forall(identity) && points.forall(identity)
  }

  private val nan = Double.NaN

  property("Double, default ordering (total: -0.0 < 0.0, NaN last)") =
    check(List(Double.NegativeInfinity, -1.0, -0.0, 0.0, 1.0, Double.PositiveInfinity, nan))

  property("Double, IEEE ordering (-0.0 equals 0.0)") = {
    implicit val ord: Ordering[Double] = Ordering.Double.IeeeOrdering
    check(List(Double.NegativeInfinity, -1.0, -0.0, 0.0, 1.0, Double.PositiveInfinity))
  }

  property("Float, default ordering") =
    check(List(Float.NegativeInfinity, -1.0F, -0.0F, 0.0F, 1.0F, Float.PositiveInfinity, Float.NaN))

  property("java.math.BigDecimal, equal values with different scale") = {
    def d(s: String) = new java.math.BigDecimal(s)
    check(List(d("0"), d("1.0"), d("1.00"), d("2"), d("2.50"), d("2.5")))
  }

  property("scala BigDecimal") =
    check(List(BigDecimal("0"), BigDecimal("1.0"), BigDecimal("1.00"), BigDecimal("2.5"), BigDecimal("3")))

  property("String") = check(List("", "a", "ab", "b"))
}
