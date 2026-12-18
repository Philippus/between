package nl.gn0s1s.between

/** Evaluates every public method of `Interval` and `Relation` and encodes the results as integers, with endpoints
  * mapped to `Int` by `rank`. The field order must match `pairRow` and `pointRow` in
  * formal/lean/Between/Differential.lean.
  */
object Rows {
  val relations: List[Relation] = List(`<`, m, o, fi, di, s, is, si, d, f, oi, mi, `>`)

  private def bit(b: Boolean): Int = if (b) 1 else 0

  private def opt[T](o: Option[Interval[T]], rank: T => Int): List[Int] =
    o.fold(List(0))(i => List(1, rank(i.`-`), rank(i.`+`)))

  private def ends[T](i: Interval[T], rank: T => Int): List[Int] = List(rank(i.`-`), rank(i.`+`))

  def idx(r: Relation): Int = relations.indexOf(r)

  def ordered[T](is: Iterable[Interval[T]], rank: T => Int): List[Interval[T]] =
    is.toList.sortBy(i => (rank(i.`-`), rank(i.`+`)))

  def pairRow[T](x: Interval[T], y: Interval[T])(rank: T => Int): List[Int] = {
    val flags = List(
      x < y,
      x.before(y),
      x.precedes(y),
      x.m(y),
      x.meets(y),
      x.o(y),
      x.overlaps(y),
      x.fi(y),
      x.finishedBy(y),
      x.endedBy(y),
      x.di(y),
      x.contains(y),
      x.s(y),
      x.starts(y),
      x.si(y),
      x.startedBy(y),
      x.d(y),
      x.during(y),
      x.f(y),
      x.finishes(y),
      x.ends(y),
      x.oi(y),
      x.overlappedBy(y),
      x.mi(y),
      x.metBy(y),
      x > y,
      x.after(y),
      x.precededBy(y),
      x.abuts(y),
      x.encloses(y),
      x.enclosedBy(y)
    ).map(bit)
    flags ++ List(idx(x.findRelation(y))) ++ relations.map(r => bit(r(x, y))) ++
      opt(x.gap(y), rank) ++ opt(x.intersection(y), rank) ++ opt(x.union(y), rank) ++ ends(x.span(y), rank) ++
      ordered(x.minus(y), rank).flatMap(ends(_, rank))
  }

  def pointRow[T](x: Interval[T], p: T)(rank: T => Int): List[Int] =
    List(x.after(p), x.before(p), x.contains(p), x.endsAt(p), x.startsAt(p)).map(bit) ++
      List(rank(x.clamp(p))) ++ opt(x.`with-`(p), rank) ++ opt(x.`with+`(p), rank) ++
      x.chop(p).fold(List(0)) { case (l, r) => 1 :: ends(l, rank) ++ ends(r, rank) }
}
