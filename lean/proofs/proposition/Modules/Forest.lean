import Cert
namespace KTable

def Chunk (p q m : ℕ) := ∀ r, Above p r ↔ Seen root ⟨true,m⟩ r ∨ Above q r

def forest (p q : ℕ) : List (ℕ × Tree) → Mark
| [] => guardMark (p == q) zero
| (s,t)::ts => guardMark (adjacent p s) ((walk root p p true t).merge (forest s q ts))

theorem forestSpec {p q r : ℕ} (ts : List (ℕ × Tree)) (h : (forest p q ts).ok = true) :
    Above p r ↔ Seen root (forest p q ts) r ∨ Above q r := by
  induction ts generalizing p with
  | nil =>
    rw [forest] at h ⊢
    have e := eq_of_beq (guardOk h).1
    subst p
    change _ ↔ Seen root zero r ∨ _
    simp only [emptySeen,false_or]
  | cons a ts ih =>
    obtain ⟨s,t⟩ := a
    rw [forest] at h ⊢
    obtain ⟨u,v⟩ := guardOk h
    obtain ⟨a,b⟩ := joinOk v
    change _ ↔ Seen root ((walk root p p true t).merge (forest s q ts)) r ∨ _
    rw [stepAbove (nextOf u),joinSeen,walkSpec t a,or_assoc,← ih b]

theorem chunkCert (p q : ℕ) (ts : List (ℕ × Tree)) (m : ℕ)
    (h : cert (forest p q ts) m = true) : Chunk p q m := by
  have e := unpack h
  intro r
  rw [← e]
  exact forestSpec ts (by rw [e])

theorem single {p q m : ℕ} (a : Covers m (Path p p true))
    (h : adjacent p q = true) : Chunk p q m := by
  intro r
  rw [stepAbove (nextOf h), a r]

theorem chain {p q s u v : ℕ} (a : Chunk p q u) (b : Chunk q s v)
    (m : ℕ) (h : u ||| v = m) : Chunk p s m := by
  subst m
  intro r
  change _ ↔ Seen root (Mark.merge ⟨true,u⟩ ⟨true,v⟩) r ∨ _
  rw [a r,b r,joinSeen,or_assoc]

theorem finish {q : ℕ} (a : Chunk 2 q (2^10000-1)) (h : limit < q*q) (r : ℕ) :
    (r ≤ limit ∧ karttunenBlock r) ↔ ∃ i, i < 10000 ∧ root i = r := by
  have e := a r
  rw [allSeen (f := root) (r := r) ⟨true,2^10000-1⟩ rfl,or_iff_left (lastAbove h)] at e
  exact (and_congr_right fun _ => two.symm).trans e
end KTable
