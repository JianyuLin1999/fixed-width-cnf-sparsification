import Mathlib.Tactic

/-! Exact finite enumeration for marking one block via a uniform color.
Every involved block independently receives a color in Fin (r+1). Color
zero is marked. The first coordinate denotes the distinguished block;
the other d coordinates enumerate the distinct remaining witness blocks. -/

namespace FixedWidthActivation

abbrev Colorings (r d : ℕ) := Fin (r+1) × (Fin d → Fin (r+1))

abbrev Hit (r d : ℕ) := { a : Colorings r d // a.1 = 0 ∧ ∀ j, a.2 j ≠ 0 }

def hitEquiv (r d : ℕ) : Hit r d ≃ (Fin d → Fin r) where
  toFun a j := (a.val.2 j).pred (a.property.2 j)
  invFun f := ⟨(0, fun j => (f j).succ), rfl, fun j => Fin.succ_ne_zero _⟩
  left_inv a := by
    apply Subtype.ext
    apply Prod.ext
    · exact a.property.1.symm
    · funext j
      simp
  right_inv f := by funext j; simp

theorem hit_count (r d : ℕ) : Fintype.card (Hit r d) = r^d := by
  rw [Fintype.card_congr (hitEquiv r d)]
  simp

theorem colorings_count (r d : ℕ) : Fintype.card (Colorings r d) = (r+1)^(d+1) := by
  simp [Colorings, pow_succ, Nat.mul_comm]

theorem bernoulli_count (r d : ℕ) :
    (r+1)^(d+1) ≤ (r+1)*r^d + d*(r+1)^d := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hle : (d*(r+1)^d)*r ≤ (d*(r+1)^d)*(r+1) :=
      Nat.mul_le_mul_left _ (Nat.le_succ _)
    calc
      (r+1)^(d+1+1) = r*(r+1)^(d+1)+(r+1)^(d+1) := by ring
      _ ≤ r*((r+1)*r^d+d*(r+1)^d)+(r+1)^(d+1) :=
        Nat.add_le_add_right (Nat.mul_le_mul_left _ ih) _
      _ ≤ (r+1)*r^(d+1)+(d+1)*(r+1)^(d+1) := by
        simp only [pow_succ]
        nlinarith only [hle]

/-- The witness activation event occupies at least 1/(2m) of the
colorings, for m=r+1 ≥ 2d. Counts are exact and no probability model
outside these finite independent coordinates is assumed. -/
theorem activation_count (r d : ℕ) (hd : 2*d ≤ r+1) :
    Fintype.card (Colorings r d) ≤ 2*(r+1)*Fintype.card (Hit r d) := by
  rw [colorings_count, hit_count]
  have hb := bernoulli_count r d
  have hx := Nat.mul_le_mul_right ((r+1)^d) hd
  simp only [pow_succ] at hb ⊢
  nlinarith only [hb,hx]

theorem activation_probability (r d k : ℕ) (hk : 1 ≤ k)
    (colors : r+1 = 2*k) (width : d ≤ k-1) :
    (1:ℚ)/(4*k) ≤ (Fintype.card (Hit r d) : ℚ) / (Fintype.card (Colorings r d) : ℚ) := by
  have h := activation_count r d (by omega)
  have htot : 0 < Fintype.card (Colorings r d) := by rw [colorings_count]; positivity
  have hden : (0:ℚ) < 4*k := by positivity
  apply (div_le_div_iff₀ hden (by exact_mod_cast htot)).2
  simp only [one_mul]
  have h' : Fintype.card (Colorings r d) ≤ Fintype.card (Hit r d) * (4*k) := by
    have scale : 2*(r+1) = 4*k := by omega
    exact h.trans_eq ((congrArg (fun x : ℕ => x * Fintype.card (Hit r d)) scale).trans (Nat.mul_comm _ _))
  exact_mod_cast h'

#print axioms hit_count
#print axioms colorings_count
#print axioms bernoulli_count
#print axioms activation_count
#print axioms activation_probability

end FixedWidthActivation
