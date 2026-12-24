import Store
namespace KTable

def prefixSum (i : ℕ) := ((List.range i).map karttunenGap).sum

def prev (i : ℕ) := if i = 0 then 0 else root (i-1)

def agrees (i : ℕ) := decide (prev i + karttunenGap i = root i ∧ 0 < karttunenGap i)

def rowTest (j : ℕ) := (List.range 100).all fun i => agrees (100*j+i)

theorem prefixEq (test : ∀ i, i < 10000 → agrees i = true)
    (i : ℕ) (h : i < 10000) : prefixSum (i+1) = root i := by
  have step : ∀ j, prefixSum (j+1) = prefixSum j + karttunenGap j := by
    intro j
    simp [prefixSum,List.range_succ]
  induction i with
  | zero =>
    rw [step, show prefixSum 0 = prev 0 by rfl]
    exact (of_decide_eq_true (test 0 h)).1
  | succ i ih =>
    rw [step,ih (by omega)]
    have a := (of_decide_eq_true (test (i+1) h)).1
    simpa [prev] using a

theorem increasing (test : ∀ i, i < 10000 → agrees i = true)
    (i j : ℕ) (h : i < j) (l : j < 10000) : root i < root j := by
  induction j with
  | zero => omega
  | succ j ih =>
    obtain ⟨a,b⟩ := of_decide_eq_true (test (j+1) l)
    simp [prev] at a
    rcases (Nat.le_of_lt_succ h).eq_or_lt with e|e
    · subst i; omega
    have := ih e (by omega)
    omega
end KTable
