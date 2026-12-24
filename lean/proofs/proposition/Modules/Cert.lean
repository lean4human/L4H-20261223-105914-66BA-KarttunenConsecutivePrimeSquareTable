import Store
import Tree
namespace KTable

def Covers (m : ℕ) (P : ℕ → Prop) := ∀ r, Seen root ⟨true,m⟩ r ↔ P r

def cert (a : Mark) (m : ℕ) := a.ok && a.bits == m

theorem unpack {a : Mark} {m : ℕ} (h : cert a m = true) : a = ⟨true,m⟩ := by
  cases a
  simp [cert] at h
  simp [h]

theorem treeCert (x p : ℕ) (b : Bool) (t : Tree) (m : ℕ)
    (h : cert (walk root x p b t) m = true) : Covers m (Path x p b) := by
  have e := unpack h
  intro r
  rw [← e]
  exact walkSpec t (by rw [e])

theorem combine (x p q i : ℕ) (b : Bool) {u v : ℕ}
    (a : Covers u (Path (x*p) p b)) (c : Covers v (Path (x*q) q false)) (m : ℕ)
    (h : cert (guardMark (decide (x ≤ limit) && adjacent p q)
      ((point root x b i).merge (Mark.merge ⟨true,u⟩ ⟨true,v⟩))) m = true) :
    Covers m (Path x p b) := by
  have e := unpack h
  obtain ⟨l,g⟩ := guardOk (congrArg Mark.ok e)
  obtain ⟨w,n⟩ := Bool.and_eq_true_iff.mp l
  intro r
  rw [← e]
  change Seen root ((point root x b i).merge (Mark.merge ⟨true,u⟩ ⟨true,v⟩)) r ↔ _
  rw [joinSeen,oneSeen (joinOk g).1,joinSeen,a r,c r,cut (nextOf n) (of_decide_eq_true w)]
end KTable
