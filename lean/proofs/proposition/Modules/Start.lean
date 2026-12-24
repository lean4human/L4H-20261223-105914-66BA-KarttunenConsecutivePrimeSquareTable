import Trail
namespace KTable

def Starts (p x : ℕ) := karttunenBlock x ∧ ∀ r ∈ x.primeFactors, p ≤ r

variable {p q x y : ℕ}

theorem first (hp : p.Prime) : Starts p (p*y) ↔ Trail p true y := by
  constructor
  · rintro ⟨⟨h,k,f⟩,l⟩
    have hy := Nat.pos_of_mul_pos_left h
    have pm := (splitMem hp hy p).mpr (.inl rfl)
    refine ⟨hy,fun r hr => l r ((splitMem hp hy r).mpr (.inr hr)), ?_, ?_⟩
    · intro r hr s hs a c
      exact ((splitMem hp hy s).mp (f p pm r ((splitMem hp hy r).mpr (.inr hr))
        s hs a c)).resolve_left a.ne'
    · intro _
      obtain ⟨r,hr,s,hs,ne⟩ := Finset.one_lt_card.mp k
      by_cases e : p = r
      · subst r
        exact ⟨s,((splitMem hp hy s).mp hs).resolve_left ne.symm,lt_of_le_of_ne (l s hs) ne⟩
      exact ⟨r,((splitMem hp hy r).mp hr).resolve_left (Ne.symm e),lt_of_le_of_ne (l r hr) e⟩
  intro t
  have l : ∀ r ∈ (p*y).primeFactors, p ≤ r := by
    intro r hr
    rcases (splitMem hp t.pos r).mp hr with rfl|a
    · exact le_rfl
    exact t.lower r a
  refine ⟨⟨Nat.mul_pos hp.pos t.pos,?_,?_⟩,l⟩
  · obtain ⟨r,hr,h⟩ := t.extra rfl
    exact Finset.one_lt_card.mpr ⟨p,(splitMem hp t.pos p).mpr (.inl rfl),r,
      (splitMem hp t.pos r).mpr (.inr hr),h.ne⟩
  intro a ha r hr s hs u v
  have z := lt_of_le_of_lt (l a ha) u
  exact (splitMem hp t.pos s).mpr (.inr (t.full r
    (((splitMem hp t.pos r).mp hr).resolve_left (z.trans v).ne') s hs z v))

theorem startSplit (n : Next p q) : Starts p x ↔
    (∃ y, x = p*y ∧ Trail p true y) ∨ Starts q x := by
  constructor
  · intro h
    by_cases d : p ∣ x
    · obtain ⟨y,rfl⟩ := d
      exact .inl ⟨y,rfl,(first n.left).mp h⟩
    refine .inr ⟨h.1,?_⟩
    intro r hr
    obtain ⟨a,c,_⟩ := Nat.mem_primeFactors.mp hr
    exact n.least r a (lt_of_le_of_ne (h.2 r hr) (by rintro rfl; contradiction))
  rintro (⟨y,rfl,t⟩|h)
  · exact (first n.left).mpr t
  exact ⟨h.1, fun r hr => n.lt.le.trans (h.2 r hr)⟩

theorem bound (s : Starts p x) : p*p ≤ x := by
  obtain ⟨r,hr,u,hu,ne⟩ := Finset.one_lt_card.mp s.1.2.1
  have a := Nat.mem_primeFactors.mp hr
  have b := Nat.mem_primeFactors.mp hu
  have c := (Nat.coprime_primes a.1 b.1).mpr ne
  exact (Nat.mul_le_mul (s.2 r hr) (s.2 u hu)).trans
    (Nat.le_of_dvd s.1.1 (c.mul_dvd_of_dvd_of_dvd a.2.1 b.2.1))

theorem two : Starts 2 x ↔ karttunenBlock x :=
  ⟨And.left, fun h => ⟨h,fun _ hr => (Nat.mem_primeFactors.mp hr).1.two_le⟩⟩
end KTable
