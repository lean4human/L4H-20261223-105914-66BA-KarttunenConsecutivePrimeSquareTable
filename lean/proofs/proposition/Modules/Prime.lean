import Mathlib.Data.Nat.Prime.Factorial
import Trail
namespace KTable
def cap (x : ℕ) := if x < 4 then 1 else if x < 25 then 4 else if x < 289 then 16 else if x < 4225 then 64 else if x < 66049 then 256 else 600

def check (x : ℕ) := decide (2 ≤ x ∧ x < (cap x + 1)^2 ∧ Nat.gcd x (cap x).factorial = 1)

theorem checked (x : ℕ) (h : check x = true) : Nat.Prime x := by
  obtain ⟨a,b,c⟩ := of_decide_eq_true h
  by_contra notp
  have u := Nat.minFac_sq_le_self (by omega : 0 < x) notp
  have p := Nat.minFac_prime (by omega : x ≠ 1)
  have d : x.minFac ≤ cap x := by
    by_contra! e
    have := Nat.pow_le_pow_left e 2
    exact (not_lt_of_ge (this.trans u)) b
  have dv := Nat.dvd_gcd (Nat.minFac_dvd x) (Nat.dvd_factorial p.pos d)
  rw [c] at dv
  exact p.not_dvd_one dv

theorem complete {x : ℕ} (h : x.Prime) (l : x < 66049) : check x = true := by
  have u := h.two_le
  have a : cap x < x ∧ x < (cap x + 1)^2 := by
    unfold cap
    have : x ≠ 4 := by rintro rfl; revert h; decide
    split_ifs <;> simp +arith <;> omega
  have g := h.coprime_iff_not_dvd.mpr (mt h.dvd_factorial.mp (not_le.mpr a.1))
  exact decide_eq_true ⟨u,a.2,g.gcd_eq_one⟩

def gap (p k : ℕ) : Bool :=
  (List.range k).all fun i => !(check (p+1+i))

def adjacent (p q : ℕ) : Bool :=
  check p && check q && decide (p < q ∧ q < 66049) && gap p (q-p-1)

theorem nextOf {p q : ℕ} (h : adjacent p q = true) : Next p q := by
  simp only [adjacent,Bool.and_eq_true,decide_eq_true_eq,gap,List.all_eq_true,
    List.mem_range,Bool.not_eq_true'] at h
  obtain ⟨⟨⟨a,b⟩,c,d⟩,e⟩ := h
  refine ⟨checked p a,checked q b,c,?_⟩
  intro r hr l
  by_contra! g
  have u := e (r-p-1) (by omega)
  rw [show p+1+(r-p-1) = r by omega,complete hr (g.trans d)] at u
  contradiction
end KTable
