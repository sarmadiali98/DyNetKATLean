import NetKATLean.Full.RegionSearch
import Mathlib.Logic.Function.Iterate

namespace DyNetKAT.NetKAT.Full.SilentSquare

open FieldDD (Pkt)
open RegionSearch
open Function

variable {Key : Type} [DecidableEq Key] {d n : Nat}

abbrev Matrix (Key : Type) (d n : Nat) := List (Key × Store Key d n)

def row : Matrix Key d n → Key → Store Key d n
  | [], _ => []
  | (found,r) :: rest, key => if found = key then r else row rest key

private def nonempty (xs : Store Key d n) : Store Key d n :=
  xs.filter fun entry => !SPP.sparseEmpty d entry.2

private theorem decode_nonempty (x : Pkt d n) (xs : Store Key d n) :
    decode x (nonempty xs) = decode x xs := by
  ext ⟨key,y⟩
  rw [mem_decode, mem_decode]
  constructor
  · rintro ⟨t,h,ev⟩
    exact ⟨t,(List.mem_filter.mp h).1,ev⟩
  · rintro ⟨t,h,ev⟩
    have ht : SPP.sparseEmpty d t ≠ true :=
      fun e => (SPP.sparseEmpty_eq_true t).mp e x y ev
    exact ⟨t,List.mem_filter.mpr ⟨h,by simp [ht]⟩,ev⟩

def square (group : Store Key d n → Store Key d n) (matrix : Matrix Key d n) :
    Matrix Key d n :=
  matrix.map fun (key,r) => (key,nonempty (group (step (row matrix) r)))

private theorem row_map (f : Store Key d n → Store Key d n) (empty : f [] = [])
    (matrix : Matrix Key d n) (key : Key) :
    row (matrix.map fun (k,r) => (k,f r)) key = f (row matrix key) := by
  induction matrix with
  | nil => exact empty.symm
  | cons entry rest ih =>
    obtain ⟨k,r⟩ := entry
    by_cases h : k = key <;> simp [row,h,ih]

noncomputable def applyMatrix (matrix : Matrix Key d n) (s : Finset (Key × Pkt d n)) :
    Finset (Key × Pkt d n) := s.biUnion fun (key,x) => decode x (row matrix key)

theorem apply_square (group : Store Key d n → Store Key d n) (empty : group [] = [])
    (group_correct : ∀ x xs, decode x (group xs) = decode x xs)
    (matrix : Matrix Key d n) (s : Finset (Key × Pkt d n)) :
    applyMatrix (square group matrix) s = applyMatrix matrix (applyMatrix matrix s) := by
  ext ⟨key,y⟩
  have sq (c : Key) :
      row (square group matrix) c = nonempty (group (step (row matrix) (row matrix c))) :=
    row_map (fun r => nonempty (group (step (row matrix) r))) (by simp [step,empty,nonempty]) matrix c
  unfold applyMatrix
  simp only [Finset.mem_biUnion, Prod.exists, sq, decode_nonempty, group_correct, decode_step]
  constructor
  · rintro ⟨c,x,h,k,z,hz,hy⟩
    exact ⟨k,z,⟨c,x,h,hz⟩,hy⟩
  · rintro ⟨k,z,⟨c,x,h,hz⟩,hy⟩
    exact ⟨c,x,h,k,z,hz,hy⟩

/-- Square the reflexive relation until its rows stop changing, with a
doubling bound derived by the caller from the finite state carrier. -/
def power (group : Store Key d n → Store Key d n) :
    Nat → Matrix Key d n → Matrix Key d n
  | 0, matrix => matrix
  | fuel+1, matrix =>
      let next := square group matrix
      if next = matrix then matrix else power group fuel next

theorem apply_power (group : Store Key d n → Store Key d n) (empty : group [] = [])
    (group_correct : ∀ x xs, decode x (group xs) = decode x xs)
    (fuel : Nat) (matrix : Matrix Key d n) (s : Finset (Key × Pkt d n)) :
    applyMatrix (power group fuel matrix) s = (applyMatrix matrix)^[2 ^ fuel] s := by
  induction fuel generalizing matrix s with
  | zero => simp [power]
  | succ fuel ih =>
    rw [power]
    have stepEq : applyMatrix (square group matrix) =
        (applyMatrix matrix)^[2] := by
      funext t
      rw [apply_square group empty group_correct]
      simp [Function.iterate_succ_apply']
    split
    · rename_i stable
      rw [stable] at stepEq
      have fixed (t) : applyMatrix matrix (applyMatrix matrix t) = applyMatrix matrix t := by
        symm
        simpa [Function.iterate_succ_apply'] using congrFun stepEq t
      have all (k : Nat) : (applyMatrix matrix)^[k+1] s = applyMatrix matrix s := by
        induction k with
        | zero => simp
        | succ k ih => rw [Function.iterate_succ_apply',ih,fixed]
      have pos : 2 ^ (fuel+1) ≠ 0 := Nat.ne_of_gt (Nat.two_pow_pos _)
      obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero pos
      rw [hk, all]
    · rw [ih, stepEq, ← Function.iterate_mul]
      rw [show 2 ^ (fuel + 1) = 2 * 2 ^ fuel by simp [pow_succ, Nat.mul_comm]]

theorem decode_apply (graph : Matrix Key d n) (x : Pkt d n) (xs : Store Key d n) :
    decode x (step (row graph) xs) = applyMatrix graph (decode x xs) := by
  ext ⟨key,y⟩
  rw [decode_step, applyMatrix, Finset.mem_biUnion]
  simp [Prod.exists]

end DyNetKAT.NetKAT.Full.SilentSquare
