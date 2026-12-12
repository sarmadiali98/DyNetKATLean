package nkpl

import java.nio.file.{Files, Path}

object KatchBenchmark {
  private def parse(line: String, fields: Int, values: Int): NK = {
    var stack = List.empty[NK]
    for (token <- line.split(" ")) {
      stack = (token, stack) match {
        case ("zero", _) => Sum(Set.empty[NK]) :: stack
        case ("one", _) => Seq(Nil) :: stack
        case ("star", p :: rest) => Star(p) :: rest
        case ("seq", q :: p :: rest) => Seq(List(p, q)) :: rest
        case ("union", q :: p :: rest) => Sum(Set(p, q)) :: rest
        case _ =>
          val Array(op, field, value) = token.split(":"): @unchecked
          val f = field.toInt
          val v = value.toInt
          require(0 <= f && f < fields && 0 <= v && v < values)
          val atom = op match {
            case "test" => Test(f, v)
            case "not" => TestNE(f, v)
            case "set" => Mut(f, v)
            case _ => throw new IllegalArgumentException(token)
          }
          atom :: stack
      }
    }
    require(stack.size == 1)
    stack.head
  }

  def main(args: Array[String]): Unit = {
    val lines = Files.readAllLines(Path.of(args(0)))
    require(lines.size() == 4)
    val fields = lines.get(0).toInt
    val values = lines.get(1).toInt
    val left = lines.get(2)
    val right = lines.get(3)
    for (_ <- 0 until args(1).toInt) {
      clearCaches()
      val parseStart = System.nanoTime()
      val p = parse(left, fields, values)
      val q = parse(right, fields, values)
      val start = System.nanoTime()
      val verdict = Bisim.bisim(p, q)
      val stop = System.nanoTime()
      println(s"$verdict,${start - parseStart},${stop - start}")
    }
  }
}
