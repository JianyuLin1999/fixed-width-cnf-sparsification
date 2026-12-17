import DescriptionBill

/-!
# All width and auxiliary budgets in a common book
-/
namespace Robust.Budget
open Finset Filter Scale Typical Typical.Budget Typical.ProjectedDictionary Flagship.Projected Flagship.Grouping
open scoped Classical Topology
noncomputable section
variable {n k w p a : ℕ} {s x b δ : ℝ}

theorem label_count (k : ℕ) (hn : 0 < n) :
    ((choices n k).card:ℝ) ≤ Real.exp (3*(k+1:ℝ)*n) := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ := zero_lt_one.trans_le hn'
  have h₁ : (n:ℝ)^k+1 ≤ Real.exp (((k:ℝ)+1)*n) := by
    have hb : (n:ℝ)^k+1 ≤ 2*(n:ℝ)^k := by linarith only [one_le_pow₀ (n:=k) hn']
    apply hb.trans
    rw [← Real.log_le_iff_le_exp (by positivity),Real.log_mul (by norm_num) (by positivity),Real.log_pow]
    linarith only [Real.log_two_lt_d9,hn',Nat.cast_nonneg (α:=ℝ) k,
      mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hn₀) (Nat.cast_nonneg (α:=ℝ) k)]
  simp only [choices,card_product,card_range,Nat.cast_mul,Nat.cast_add,Nat.cast_pow,Nat.cast_one]
  refine (mul_le_mul h₁ (mul_le_mul h₁ h₁ (by positivity) (by positivity))
    (by positivity) (by positivity)).trans ?_
  rw [← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
  exact le_of_eq (by ring)

theorem variable_count (hn : 0 < n) (hk : 2 ≤ k) (hx : 1 ≤ x) (hxn : x ≤ n)
    (hd : 0 < δ) (hd' : δ ≤ 1) (he : 3*((k:ℝ)+1)*n ≤ δ*demand n k x) :
    ((variableBook n k x δ).card:ℝ) ≤ Real.exp (4*δ*demand n k x) := by
  refine (pay _ (named_bound hn hk hx hxn hd hd')).trans
    ((mul_le_mul_of_nonneg_right (label_count k hn) (Real.exp_pos _).le).trans ?_)
  rw [← Real.exp_add,Real.exp_le_exp]
  linarith only [he,show 0 ≤ 3*((k:ℝ)+1)*n by positivity]

theorem add_piece {S : Set (Assignment (Fin n))}
    (hS : S ∈ book (Fin n) a w p) (hw : k ≤ w) (hw' : w ≤ n^k) (hp : p ≤ n^k)
    (hc : (p:ℝ)*tariff n k w a x δ ≤ δ*demand n k x) :
    points S ∈ variableBook n k x δ := by
  let b := min a (n^k)
  have he : (p:ℝ)*tariff n k w b x δ ≤ δ*demand n k x := by
    simpa only [tariff,extra,b,min_assoc,min_self] using hc
  refine mem_biUnion.mpr ⟨(w,b,p),Typical.Budget.chosen.mpr
    ⟨hw',min_le_right _ _,hp⟩,?_⟩
  rw [named,if_pos ⟨hw,he⟩,catalogue]
  exact mem_image_of_mem points (by rwa [cap_book hp])

theorem eligible {A : Type} {F : CNF (Fin n ⊕ A)} (hn : k ≤ n) (hk : 2 ≤ k)
    (hx : 1 ≤ x) (hxn : x ≤ n) (hd : 0 < δ) (hd' : δ ≤ 1/4)
    (hw : k ≤ w) (hf : Width F w)
    (hc : (F.card:ℝ)*tariff n k w (usable F) x δ ≤ δ*demand n k x) :
    piece F ∈ variableBook n k x δ := by
  have hs := capped (by omega) hk hx hxn hd hd' hc
  have hp := (Nat.le_mul_of_pos_right _ (by omega : 0 < w)).trans hs
  by_cases he : 0 < F.card
  · exact add_piece (usable_mem (hk.trans hw) hf) hw ((Nat.le_mul_of_pos_left _ he).trans hs) hp hc
  have he' : F.card = 0 := by omega
  have hf' : Width F k := by simp [Width,card_eq_zero.mp he']
  exact add_piece (usable_mem hk hf') le_rfl
    (hn.trans (Nat.le_self_pow (by omega) _)) hp
    (by simpa only [he',Nat.cast_zero,zero_mul] using hc)

end
end Robust.Budget
