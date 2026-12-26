import FiberBaseline
import FiberScalars
import FiberThreshold

/-!
# Available vertices with a specified minimum probability
-/
namespace Flagship.Containers.Routing.Fibers
open Finset Function Fragments Real
open Vertex
open Erasure (IdealOn Inside)
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v} {J : Finset I}
variable {H G K : Graph V} {W X Y Z U S F E B R A : Finset V} {i : V}
variable {f g h l : Finset V → ℝ} {a b c d p q P t s x y z w M T u₀ α β γ ρ ℓ δ η : ℝ}
variable {j k r m n : ℕ}

theorem mesh_small (hk : 4 ≤ k) : mesh k ≤ 1/16 := by
  have he := mesh_anti hk
  norm_num [mesh] at he
  exact he

theorem one_level (hr : ranked H W r) (ht : Heavy q T H)
    (hq : 0 < q) (hh : Erasure.scale r*q ≤ p) (hu : p < 1)
    (hA : A ⊆ W) (hB : B ⊆ W) (hd : Disjoint B A)
    (hk : 4 ≤ k) (hb : ∀ i ∈ B, 6*mesh k ≤ avail W p H i) :
    A.card + 3*mesh k^7*B.card - 2*(deficit W p H A+1)/mesh k^4 ≤
      spare W p q T + 2/clock p := by
  have hp := (mul_pos (Erasure.scale_pos r) hq).trans_le hh
  have hl := clock_pos hp hu
  have hn := deficit_nn hp hu hr.base A
  have hη := mesh_pos k
  have hv := mesh_small hk
  let M := clock p*(deficit W p H A+1)/mesh k
  have hm : 0 < M := by unfold M; positivity
  have hm' : clock p*deficit W p H A ≤ M*mesh k := by
    rw [show M*mesh k = _ from div_mul_cancel₀ _ hη.ne']
    linarith only [hl]
  have hm'' := hm'.trans (mul_le_of_le_one_right hm.le (show mesh k ≤ 1 by linarith))
  have hi := good_ideal hp hu hr.base hA hm'' B
  have he₂ := cut_loss hp hu hr.base hB hi (good_hit hp hu hr.base hA hd hm hm')
  have hc := discounted hr ht hq.le (show 0 < mesh k^6 by positivity)
    (pow_lt_one₀ hη.le (by linarith) (by decide)) A B
  have hT : 0 ≤ remainder W A B q T (mesh k^6) := le_max_left _ _
  have he₁ := two_prices (restrict_rank hr (A ∪ B)) hd hi hq hh hu (by omega : 1 ≤ k)
    hm.le (fun Y hy => (mem_filter.mp hy).2.trans (restrict_chance hp hu H _ A Y)) hT hc
  have he := factors hn (div_nonneg hT (by positivity)) hl hη hv (clock_bound hu) he₁ he₂
  have ha : deficit W p H B ≤ (1-6*mesh k)*B.card := by
    rw [mul_comm,←nsmul_eq_mul,←sum_const]
    exact sum_le_sum fun i hi => sub_le_sub_left (hb i hi) 1
  have hx := absorb hn ha (by positivity) hl hη hv he
  have hg := level_gain (by positivity) hl hη hv hq hp hu
    (Nat.cast_nonneg (α:=ℝ) (W \ (A ∪ B)).card)
    (le_max_right 0 (T-q*(W \ (A ∪ B)).card-q*((1-mesh k^6)*B.card))) hx
  have hw : ((W \ (A ∪ B)).card : ℝ)+((A.card:ℝ)+B.card) = W.card := by
    rw [←Nat.cast_add,←card_union_of_disjoint hd.symm,←Nat.cast_add,
      card_sdiff_add_card_eq_card (union_subset hA hB)]
  unfold spare
  linarith only [hw,hg]

end
end Flagship.Containers.Routing.Fibers
