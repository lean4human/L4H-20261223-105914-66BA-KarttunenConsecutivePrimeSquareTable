import Target
namespace KTable

structure Next (p q : ℕ) : Prop where
  left : p.Prime
  right : q.Prime
  lt : p < q
  least : ∀ r : ℕ, r.Prime → p < r → q ≤ r

structure Trail (p : ℕ) (need : Bool) (y : ℕ) : Prop where
  pos : 0 < y
  lower : ∀ r ∈ y.primeFactors, p ≤ r
  full : ∀ r ∈ y.primeFactors, ∀ s : ℕ, s.Prime → p < s → s < r → s ∈ y.primeFactors
  extra : need = true → ∃ r ∈ y.primeFactors, p < r

variable {p q y : ℕ} {b : Bool}

theorem splitMem (hp : p.Prime) (hy : 0 < y) (r : ℕ) :
    r ∈ (p*y).primeFactors ↔ r = p ∨ r ∈ y.primeFactors := by
  rw [Nat.primeFactors_mul hp.ne_zero hy.ne', hp.primeFactors, Finset.mem_union, Finset.mem_singleton]

theorem repeatFactor (hp : p.Prime) : Trail p b (p*y) ↔ Trail p b y := by
  constructor
  · intro t
    have hy := Nat.pos_of_mul_pos_left t.pos
    refine ⟨hy, fun r hr => t.lower r ((splitMem hp hy r).mpr (.inr hr)), ?_, ?_⟩
    · intro r hr s hs a c
      exact ((splitMem hp hy s).mp (t.full r ((splitMem hp hy r).mpr (.inr hr)) s hs a c)).resolve_left a.ne'
    · intro hb
      obtain ⟨r,hr,a⟩ := t.extra hb
      exact ⟨r, ((splitMem hp hy r).mp hr).resolve_left a.ne', a⟩
  · intro t
    refine ⟨Nat.mul_pos hp.pos t.pos, ?_, ?_, ?_⟩
    · intro r hr
      rcases (splitMem hp t.pos r).mp hr with rfl|h
      · exact le_rfl
      exact t.lower r h
    · intro r hr s hs a c
      exact (splitMem hp t.pos s).mpr (.inr (t.full r
        (((splitMem hp t.pos r).mp hr).resolve_left (a.trans c).ne') s hs a c))
    · intro hb
      obtain ⟨r,hr,a⟩ := t.extra hb
      exact ⟨r,(splitMem hp t.pos r).mpr (.inr hr),a⟩

theorem advance (n : Next p q) (t : Trail q false y) : Trail p b (q*y) := by
  refine ⟨Nat.mul_pos n.right.pos t.pos, ?_, ?_, fun _ =>
    ⟨q,(splitMem n.right t.pos q).mpr (.inl rfl),n.lt⟩⟩
  · intro r hr
    rcases (splitMem n.right t.pos r).mp hr with rfl|h
    · exact n.lt.le
    exact n.lt.le.trans (t.lower r h)
  intro r hr s hs a c
  have l := n.least s hs a
  apply (splitMem n.right t.pos s).mpr
  rcases l.eq_or_lt with e|e
  · exact Or.inl e.symm
  exact Or.inr (t.full r (((splitMem n.right t.pos r).mp hr).resolve_left
    (e.trans c).ne') s hs e c)

theorem trailSplit (n : Next p q) : Trail p b y ↔
    (y = 1 ∧ b = false) ∨ (∃ z, y = p*z ∧ Trail p b z) ∨
      (∃ z, y = q*z ∧ Trail q false z) := by
  constructor
  · intro t
    by_cases e : y = 1
    · subst y
      left
      refine ⟨rfl, ?_⟩
      cases b
      · rfl
      obtain ⟨r,hr,_⟩ := t.extra rfl
      simp at hr
    right
    by_cases d : p ∣ y
    · obtain ⟨z,rfl⟩ := d
      exact Or.inl ⟨z,rfl,(repeatFactor n.left).mp t⟩
    have lower : ∀ r ∈ y.primeFactors, q ≤ r := by
      intro r hr
      obtain ⟨u,v,_⟩ := Nat.mem_primeFactors.mp hr
      apply n.least r u
      exact lt_of_le_of_ne (t.lower r hr) (by rintro rfl; contradiction)
    obtain ⟨r,pr,dr⟩ := Nat.exists_prime_and_dvd e
    have hr := Nat.mem_primeFactors.mpr ⟨pr,dr,t.pos.ne'⟩
    have dq : q ∣ y := by
      rcases (lower r hr).eq_or_lt with h|h
      · exact h.symm ▸ dr
      exact (Nat.mem_primeFactors.mp (t.full r hr q n.right n.lt h)).2.1
    have u : Trail q false y := ⟨t.pos,lower, fun r hr s hs l =>
      t.full r hr s hs (n.lt.trans l), by simp⟩
    obtain ⟨z,rfl⟩ := dq
    exact Or.inr ⟨z,rfl,(repeatFactor n.right).mp u⟩
  rintro (⟨rfl,rfl⟩|⟨z,rfl,t⟩|⟨z,rfl,t⟩)
  · exact ⟨by decide,by simp,by simp,by simp⟩
  · exact (repeatFactor n.left).mpr t
  exact advance n t
end KTable
