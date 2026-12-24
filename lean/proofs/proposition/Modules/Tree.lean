import Bits
import Prime
namespace KTable

inductive Tree
| over
| leaf (i : ℕ)
| fork (i q : ℕ) (a b : Tree)

def guardMark (g : Bool) (m : Mark) : Mark := ⟨g && m.ok,m.bits⟩

theorem guardOk {g : Bool} {m : Mark} (h : (guardMark g m).ok = true) :
    g = true ∧ m.ok = true := Bool.and_eq_true_iff.mp h

def walk (f : ℕ → ℕ) (x p : ℕ) (b : Bool) : Tree → Mark
| .over => guardMark (decide (limit < x)) zero
| .leaf i => guardMark (decide (x ≤ limit ∧ limit < x*p)) (point f x b i)
| .fork i q a c =>
  guardMark (decide (x ≤ limit) && adjacent p q)
    ((point f x b i).merge ((walk f (x*p) p b a).merge (walk f (x*q) q false c)))

theorem walkSpec {f : ℕ → ℕ} {x p r : ℕ} {b : Bool} (t : Tree)
    (h : (walk f x p b t).ok = true) : Seen f (walk f x p b t) r ↔ Path x p b r := by
  induction t generalizing x p b with
  | over =>
    rw [walk] at h ⊢
    have u := of_decide_eq_true (guardOk h).1
    exact iff_of_false emptySeen (large u)
  | leaf i =>
    rw [walk] at h ⊢
    obtain ⟨a,g⟩ := guardOk h
    obtain ⟨l,k⟩ := of_decide_eq_true a
    exact (oneSeen g).trans (tip l k).symm
  | fork i q a c ih jh =>
    rw [walk] at h ⊢
    obtain ⟨u,g⟩ := guardOk h
    obtain ⟨l,n⟩ := Bool.and_eq_true_iff.mp u
    obtain ⟨m,v⟩ := joinOk g
    obtain ⟨s,z⟩ := joinOk v
    change Seen f ((point f x b i).merge ((walk f (x*p) p b a).merge
      (walk f (x*q) q false c))) r ↔ _
    rw [joinSeen,oneSeen m,joinSeen,ih s,jh z,cut (nextOf n) (of_decide_eq_true l)]
end KTable
