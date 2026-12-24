import Link
namespace KTable

def field (l : List Char) :=
  (l.take 4).foldl (fun s c => 32 * s +
    (if c.toNat ≤ 90 then c.toNat - 65 else c.toNat - 71)) 0

def scan (l : List Char) (i : ℕ) : ℕ → Bool
| 0 => true
| k+1 => decide (prev i + field l = root i ∧ 0 < field l) && scan (l.drop 4) (i+1) k

theorem scanSpec {l : List Char} {i n : ℕ} (h : scan l i n = true)
    (j : ℕ) (a : j < n) :
    prev (i+j) + field (l.drop (4*j)) = root (i+j) ∧ 0 < field (l.drop (4*j)) := by
  induction n generalizing i j l with
  | zero => omega
  | succ n ih =>
    rw [scan,Bool.and_eq_true,decide_eq_true_eq] at h
    cases j with
    | zero => simpa using h.1
    | succ j =>
      have t := ih h.2 j (by omega)
      rw [List.drop_drop,show i+1+j = i+(j+1) by omega,show 4+4*j = 4*(j+1) by omega] at t
      exact t

def Valid (j : ℕ) (s : String) := scan s.toList (100*j) 100 = true

theorem raw (j : ℕ) (l : List Char) (h : scan l (100*j) 100 = true) :
    Valid j (String.ofList l) := by
  unfold Valid
  rw [String.toList_ofList,h]

def row (j : ℕ) := Valid j ((karttunenRows[j]?).getD "")

theorem fromRows (rows : ∀ j, j < 100 → row j) (i : ℕ) (h : i < 10000) :
    agrees i = true := by
  have u := rows (i/100) (by omega)
  unfold row Valid at u
  have e := scanSpec u (i%100) (by omega)
  rw [Nat.div_add_mod] at e
  exact decide_eq_true e
end KTable
