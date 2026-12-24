import Path
namespace KTable

structure Mark where
  ok : Bool
  bits : ℕ

def Seen (f : ℕ → ℕ) (m : Mark) (r : ℕ) :=
  ∃ i, m.bits.testBit i = true ∧ f i = r

def Mark.merge (a b : Mark) : Mark := ⟨a.ok && b.ok, a.bits ||| b.bits⟩
def zero : Mark := ⟨true,0⟩
def point (f : ℕ → ℕ) (x : ℕ) (b : Bool) (i : ℕ) : Mark :=
  if b then zero else ⟨f i == x,2^i⟩

variable {f : ℕ → ℕ} {a b : Mark} {r x i : ℕ} {w : Bool}

theorem joinSeen : Seen f (a.merge b) r ↔ Seen f a r ∨ Seen f b r := by
  simp only [Seen,Mark.merge,Nat.testBit_or,Bool.or_eq_true,or_and_right,exists_or]

theorem joinOk (h : (a.merge b).ok = true) : a.ok = true ∧ b.ok = true :=
  Bool.and_eq_true_iff.mp h

theorem emptySeen : ¬Seen f zero r := by
  simp [Seen,zero]

theorem oneSeen (h : (point f x w i).ok = true) :
    Seen f (point f x w i) r ↔ w = false ∧ r = x := by
  cases w
  · simp [point] at h
    simp [Seen,point,Nat.testBit_two_pow,h,eq_comm]
  simp [point,emptySeen]

theorem allSeen (m : Mark) (h : m.bits = 2^10000-1) :
    Seen f m r ↔ ∃ i, i < 10000 ∧ f i = r := by
  simp only [Seen,h,Nat.testBit_two_pow_sub_one,decide_eq_true_eq]
end KTable
