import RatioLocal
import FutureTilt
import FutureBlocks

/-!
# An inner downset selected by two-time loss and the number of forbidden vertices
-/
namespace Flagship.Containers.Routing.Regular
open Finset Function Fragments Sprinkle Expansion
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B L K : Graph V} {W X Y S E F U T P I C : Finset V}
variable {q p x y t a δ b u c z M R d₀ : ℝ} {m k n r i h s l j d : ℕ} {v : V}
variable {α β γ c₀ θ B₀ : ℝ}
open RatioBound

/-- Legal sets for A on W are legal for K. -/
def Refines (W : Finset V) (A K : Graph V) : Prop :=
  ∀ Y ⊆ W, Legal A Y → Legal K Y

/-- Penalize excess loss between scales relative to the forced singleton cost. -/
def fee (K : Graph V) (W : Finset V) (p : ℝ) :=
  D K W p ∅ - 2 * D K W (p/4) ∅ - (p/4) * (blocked K W ∅).card

structure Optimal (K : Graph V) (W : Finset V) (p : ℝ) : Prop where
  legal : Legal K ∅
  prefer : ∀ A : Graph V, Legal A ∅ → Refines W A K → fee K W p ≤ fee A W p

theorem four (hp : 0 ≤ p) (hk : Legal K ∅) (W : Finset V) :
    4 * D K W (p/4) ∅ ≤ D K W p ∅ := by
  have hm : Antitone (okay K) := by
    intro X Y h
    by_cases h' : Legal K Y
    · simp [okay,h',h'.mono h]
    · simp only [okay,if_neg h'];split <;> norm_num
  have hh := tensor_root (by positivity : 0 ≤ p/4)
    (f := okay K) (by intro X; unfold okay; split <;> norm_num) hm W 4
  have he : (fun X => okay K X ^ 4) = okay K := by
    funext X
    unfold okay
    split <;> norm_num
  rw [he,show ((4:ℕ):ℝ)*(p/4)=p by push_cast; ring,←start,←start] at hh
  have h := Real.log_le_log (Z_pos hp hk W) hh
  rw [Real.log_pow] at h
  unfold D
  push_cast at h
  linarith

theorem compare (hp : 0 < p) (hk : Legal K ∅) (W : Finset V) :
    D K W p ∅ ≤ 4 * fee K W p ∧ fee K W p ≤ D K W p ∅ := by
  have he := blocked_cost hp hk W
  have hs := four hp.le hk W
  have hz := D_nn (show 0 ≤ p/4 by positivity) hk W
  have hb : 0 ≤ p * ((blocked K W ∅).card:ℝ) := by positivity
  unfold fee
  constructor <;> linarith

theorem clean (K : Graph V) (W : Finset V) (p : ℝ) :
    fee (residual K ∅ W) W p = fee K W p := by
  have he : blocked (residual K ∅ W) W ∅ = blocked K W ∅ := by
    ext v
    simp only [blocked,mem_filter]
    exact and_congr_right fun hv => by
      rw [residual_legal (insert_subset hv (empty_subset W)),empty_union]
  rw [fee,fee,he,D,D,residual_Z,residual_Z]
  rfl

theorem select (hp : 0 < p) (hh : Legal H ∅) (W : Finset V) :
    ∃ K, Refines W K H ∧ Optimal K W p ∧ D K W p ∅ ≤ 4 * D H W p ∅ := by
  let pool := W.powerset.powerset.filter fun A => Legal A ∅ ∧ Refines W A H
  have norm : ∀ A, Legal A ∅ → Refines W A H → residual A ∅ W ∈ pool := by
    intro A hl hr
    refine mem_filter.mpr ⟨(mem_filter.mp (self_mem A W ∅)).1,?_,?_⟩
    · simpa using (residual_legal (empty_subset W) (S := ∅) (H := A)).mpr (by simpa)
    · intro Y hy ha
      exact hr _ hy (by simpa using (residual_legal hy).mp ha)
  have h₀ := norm H hh (fun _ _ h => h)
  obtain ⟨K,hK,hmin⟩ := exists_min_image pool (fun A => fee A W p) ⟨_,h₀⟩
  obtain ⟨hl,hr⟩ := (mem_filter.mp hK).2
  refine ⟨K,hr,⟨hl,?_⟩,?_⟩
  · intro A ha h
    have hi := hmin _ (norm A ha (fun Y hy hY => hr _ hy (h _ hy hY)))
    rwa [clean] at hi
  · have hi := hmin _ h₀
    rw [clean] at hi
    exact (compare hp hl W).1.trans
      (mul_le_mul_of_nonneg_left (hi.trans (compare hp hh W).2) (by norm_num))

end
end Flagship.Containers.Routing.Regular
