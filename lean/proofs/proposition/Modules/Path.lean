import Start
namespace KTable

def limit : ℕ := 403808989

def Path (x p : ℕ) (b : Bool) (r : ℕ) : Prop :=
  r ≤ limit ∧ ∃ y, r = x*y ∧ Trail p b y

variable {x p q r : ℕ} {b : Bool}

theorem cut (n : Next p q) (h : x ≤ limit) :
    Path x p b r ↔ (b = false ∧ r = x) ∨ Path (x*p) p b r ∨ Path (x*q) q false r := by
  constructor
  · rintro ⟨l,y,e,t⟩
    rcases (trailSplit n).mp t with ⟨rfl,a⟩|⟨z,rfl,v⟩|⟨z,rfl,v⟩
    · exact .inl ⟨a,by simpa using e⟩
    · exact .inr (.inl ⟨l,z,by rw [mul_assoc,e],v⟩)
    exact .inr (.inr ⟨l,z,by rw [mul_assoc,e],v⟩)
  rintro (⟨a,rfl⟩|⟨l,z,e,t⟩|⟨l,z,e,t⟩)
  · exact ⟨h,1,(mul_one _).symm,(trailSplit n).mpr (.inl ⟨rfl,a⟩)⟩
  · exact ⟨l,p*z,by rw [← mul_assoc,e],(repeatFactor n.left).mpr t⟩
  exact ⟨l,q*z,by rw [← mul_assoc,e],advance n t⟩

theorem large (h : limit < x) : ¬Path x p b r := by
  rintro ⟨l,y,rfl,t⟩
  exact (not_le.mpr h) ((Nat.le_mul_of_pos_right x t.pos).trans l)

theorem tip (h : x ≤ limit) (k : limit < x*p) :
    Path x p b r ↔ b = false ∧ r = x := by
  constructor
  · rintro ⟨l,y,rfl,t⟩
    have e : y = 1 := by
      by_contra u
      obtain ⟨a,pr,d⟩ := Nat.exists_prime_and_dvd u
      have g := t.lower a (Nat.mem_primeFactors.mpr ⟨pr,d,t.pos.ne'⟩)
      exact (not_le.mpr k) ((Nat.mul_le_mul_left x (g.trans (Nat.le_of_dvd t.pos d))).trans l)
    subst y
    refine ⟨?_,mul_one x⟩
    cases b
    · rfl
    obtain ⟨a,ha,_⟩ := t.extra rfl
    simp at ha
  rintro ⟨rfl,rfl⟩
  exact ⟨h,1,(mul_one _).symm,by decide,by simp,by simp,by simp⟩

def Above (p r : ℕ) := r ≤ limit ∧ Starts p r

theorem stepAbove (n : Next p q) : Above p r ↔ Path p p true r ∨ Above q r := by
  unfold Above Path
  rw [startSplit n,and_or_left]

theorem lastAbove (l : limit < p*p) : ¬Above p r :=
  fun h => (not_le.mpr l) ((bound h.2).trans h.1)
end KTable
