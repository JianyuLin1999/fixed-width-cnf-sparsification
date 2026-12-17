import HalfFibre
import RareRow

/-!
# Product formulas for independent binomial rows
-/
namespace Flagship.Containers.Routing.Half
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B : Graph V} {W X Y S : Finset V}
variable {q p K x y t a s δ : ℝ} {m k n r : ℕ}


def trial (m : ℕ) (g : ℕ → ℝ) : ℝ :=
  law (univ : Finset (Fin m)) (Real.log 2) fun S => g S.card

omit [DecidableEq V] in
theorem half_sum (W : Finset V) (f : Finset V → ℝ) :
    law W (Real.log 2) f = (∑ S ∈ W.powerset, f S) / 2^W.card := by
  simp [law,op,odds,Real.exp_log (by norm_num : (0:ℝ) < 2),show (2:ℝ)-1 = 1 by norm_num]

omit [DecidableEq V] in
theorem trial_eq (W : Finset V) (hw : W.card = m) (g : ℕ → ℝ) :
    (law W (Real.log 2) fun X => g X.card) = trial m g := by
  rw [half_sum,trial,half_sum,sum_powerset_apply_card,sum_powerset_apply_card,hw,
    card_univ,Fintype.card_fin]

theorem trial_const (m : ℕ) (c : ℝ) : trial m (fun _ => c) = c := law_const _ _ _

theorem trial_mono {f g : ℕ → ℝ} (h : ∀ i, f i ≤ g i) (m : ℕ) : trial m f ≤ trial m g :=
  law_mono (Real.log_nonneg (by norm_num)) fun S _ => h S.card

theorem row_card {v : V} {Z : Finset (V × Fin m)}
    (hz : Z ⊆ {v} ×ˢ univ) : (fibre Z v).card = Z.card := by
  have he : (fibre Z v).image (fun i => (v,i)) = Z := by
    ext z
    rcases z with ⟨u,i⟩
    constructor
    · intro hi
      obtain ⟨j,hj,he⟩ := mem_image.mp hi
      rw [←he]
      exact (mem_filter.mp hj).2
    · intro hi
      have hu : u = v := mem_singleton.mp (mem_product.mp (hz hi)).1
      subst u
      exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩,rfl⟩
  exact (card_image_of_injective _ (fun _ _ he => congrArg Prod.snd he)).symm.trans
    (congrArg card he)

theorem row_trial (v : V) (g : ℕ → ℝ) (m : ℕ) :
    (law ({v} ×ˢ (univ : Finset (Fin m))) (Real.log 2)
      fun Z => g (fibre Z v).card) = trial m g := by
  refine (law_congr (g := fun Z => g Z.card) (fun Z hz => by rw [row_card hz]) _).trans ?_
  exact trial_eq _ (by simp) g

theorem one_trial [Fintype V] (v : V) (g : ℕ → ℝ) (m : ℕ) :
    (law (univ : Finset (V × Fin m)) (Real.log 2)
      fun Z => g (fibre Z v).card) = trial m g := by
  let R := ({v} : Finset V) ×ˢ (univ : Finset (Fin m))
  have he (X : Finset (V × Fin m)) (_ : X ⊆ R) (Y : Finset (V × Fin m)) (hy : Y ⊆ univ \ R) :
      g (fibre (X ∪ Y) v).card = g (fibre X v).card * (1:ℝ) := by
    have h : fibre (X ∪ Y) v = fibre X v := by
      ext i
      have hn : (v,i) ∉ Y := fun hm => (mem_sdiff.mp (hy hm)).2 (by simp [R])
      simp [fibre,hn]
    rw [h,mul_one]
  have hh := law_product (W:=R) (U:=univ \ R) (h:=fun Z => g (fibre Z v).card)
    (f:=fun Z => g (fibre Z v).card) (g:=fun _ => 1) sdiff_disjoint.symm he (Real.log 2)
  rw [union_sdiff_of_subset (subset_univ R),law_const,mul_one] at hh
  exact hh.trans (row_trial v g m)

end
end Flagship.Containers.Routing.Half
