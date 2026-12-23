import KeepIncidence

/-!
# Comparing total incidence weight across a lower shadow
-/
namespace Flagship.Containers.Routing.Persistence
open Finset Function Fragments Shadow Pivotal
open Rounding (weight mean product Valid)
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A C G B : Graph V}
variable {W X Y Z E F S T P R D U J : Finset V} {v u i : V}
variable {a t x c y d : ℝ} {k n m r l j : ℕ}
variable {z q p h w : V → ℝ} {b : Finset V → ℝ} {f : V → V}

theorem send {g : Finset V → V → ℝ} (ha : ∀ R ∈ A, R ⊆ W)
    (hb : ∀ R ∈ A, ∀ v ∈ R, R.erase v ∈ B)
    (hg : ∀ P ∈ B, ∀ v ∈ W \ P, 0 ≤ g P v) :
    (∑ R ∈ A, ∑ v ∈ R, g (R.erase v) v) ≤ ∑ P ∈ B, ∑ v ∈ W \ P, g P v := by
  rw [sum_sigma',sum_sigma']
  let f : (Σ _ : Finset V, V) → (Σ _ : Finset V, V) := fun a => ⟨a.1.erase a.2,a.2⟩
  let h : (Σ _ : Finset V, V) → (Σ _ : Finset V, V) := fun a => ⟨insert a.2 a.1,a.2⟩
  have hsub : (A.sigma id).image f ⊆ B.sigma (fun P => W \ P) := by
    rintro _ hp
    obtain ⟨⟨R,v⟩,hr,rfl⟩ := mem_image.mp hp
    obtain ⟨hr,hv⟩ := mem_sigma.mp hr
    exact mem_sigma.mpr ⟨hb R hr v hv,mem_sdiff.mpr ⟨ha R hr hv,notMem_erase v R⟩⟩
  have hinv : Set.InjOn f ↑(A.sigma id) := by
    have hl : Set.LeftInvOn h f ↑(A.sigma id) := by
      rintro ⟨R,v⟩ hr
      have hv : v ∈ R := (mem_sigma.mp hr).2
      simp [f,h,insert_erase hv]
    exact hl.injOn
  have hle := sum_le_sum_of_subset_of_nonneg (f:=fun a => g a.1 a.2) hsub fun a hp _ =>
    hg _ (mem_sigma.mp hp).1 _ (mem_sigma.mp hp).2
  rw [sum_image hinv] at hle
  exact hle

theorem spends (hq : ∀ v, 0 ≤ q v) (hs : S ⊆ W) (hc : S.card = j) (hn : W.card ≤ n)
    (hj : j ≤ n) (ht : charge q W ≤ t) :
    (∑ v ∈ W \ S, flow q (n-j:ℝ) S v) ≤ ((n:ℝ)-j) * t * product q S := by
  have hh : ((W \ S).card:ℝ) ≤ (n:ℝ)-j := by
    rw [le_sub_iff_add_le]
    exact_mod_cast (show (W \ S).card+j ≤ n from by
      rw [card_sdiff_of_subset hs]
      have := card_le_card hs
      omega)
  have he : charge q (W \ S) + charge q S = charge q W := sum_sdiff hs
  have hq' : 0 ≤ charge q S := sum_nonneg fun i _ => hq i
  have hnj : (j:ℝ) ≤ n := by exact_mod_cast hj
  unfold flow
  rw [←mul_sum,sum_add_distrib,←mul_sum,sum_const,nsmul_eq_mul,mul_comm (product q S)]
  refine mul_le_mul_of_nonneg_right ?_ (Rounding.product_nn hq _)
  change ((n:ℝ)-j) * charge q (W \ S) + _ ≤ _
  linarith only [mul_le_mul_of_nonneg_right hh hq',
    mul_le_mul_of_nonneg_left (he.le.trans ht) (sub_nonneg.mpr hnj)]

end
end Flagship.Containers.Routing.Persistence
