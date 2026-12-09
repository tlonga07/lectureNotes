// #Sireum #Logika

import org.sireum._

def setPos(seq: ZS, pos: Z, newVal: Z): Unit = {
  Contract(
    Requires(pos >= 0, pos < seq.size),
    Modifies(seq),
    Ensures(
      seq(pos) == newVal,
      seq.size == In(seq).size,
      ∀ (0 until seq.size)(k => (k != pos) __>: (seq(k) == In(seq)(k)))
    )
  )

  seq(pos) = newVal
}
/////////// Test code ////////////////

var test: ZS = ZS(5,1,4,7)
setPos(test, 2, 100)
println("Updated sequence: ", test)
assert(test == ZS(5,1,100,7))

test = ZS(7,11)
setPos(test, 0, -5)
println("Updated sequence: ", test)
assert(test == ZS(-5,11))

setPos(test, 1, 17)
println("Updated sequence: ", test)
assert(test == ZS(-5,17))