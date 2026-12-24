import Coverage
import Link
namespace KTable

theorem lastRoot : root 9999 = limit := by decide +kernel

theorem ordered (test : ∀ i, i < 10000 → agrees i = true)
    (i j : ℕ) (h : i < j) (l : j < 10000) : karttunenTerm i < karttunenTerm j := by
  change (prefixSum (i+1))^2 < (prefixSum (j+1))^2
  rw [prefixEq test i (h.trans l),prefixEq test j l]
  exact Nat.pow_lt_pow_left (increasing test i j h l) (by decide)

theorem blockSquare (r : ℕ) : karttunenBlock (r^2) ↔ karttunenBlock r := by
  simp only [karttunenBlock,Nat.primeFactors_pow r (by decide : 2 ≠ 0)]
  exact and_congr_left fun _ => ⟨fun h => Nat.pos_of_ne_zero (fun e => by simp [e] at h),fun h => pow_pos h _⟩

theorem exactTable (test : ∀ i, i < 10000 → agrees i = true)
    (n : ℕ) (h : n ≤ karttunenTerm 9999) :
    karttunenSquare n ↔ ∃ i, i < 10000 ∧ karttunenTerm i = n := by
  have term : ∀ i, i < 10000 → karttunenTerm i = root i ^ 2 := by
    intro i l
    exact congrArg (fun x : ℕ => x^2) (prefixEq test i l)
  rw [term 9999 (by decide),lastRoot] at h
  constructor
  · rintro ⟨a,r,rfl⟩
    have b : r ≤ limit := by
      by_contra! g
      exact (not_lt_of_ge h) (Nat.pow_lt_pow_left g (by decide))
    obtain ⟨i,l,e⟩ := (coverage r).mp ⟨b,(blockSquare r).mp a⟩
    exact ⟨i,l,by rw [term i l,e]⟩
  rintro ⟨i,l,rfl⟩
  rw [term i l]
  exact ⟨(blockSquare _).mpr ((coverage _).mpr ⟨i,l,rfl⟩).2,root i,rfl⟩
end KTable
