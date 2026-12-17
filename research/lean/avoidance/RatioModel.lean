import TwoLaw
import FutureEntropy
import CoinLaw

/-!
# The largest relative survival among all admissible restrictions
-/
namespace Flagship.Containers.Routing.RatioBound
open Finset Function Fragments Sprinkle Expansion
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B L K : Graph V} {W X Y S E F U T P I C : Finset V}
variable {q p x y t a δ b u c z M R d₀ : ℝ} {m k n r i h s l j d : ℕ} {v : V}

/-- Every set allowed by K gives a valid continuation of X for H. -/
def Allows (H : Graph V) (W X : Finset V) (K : Graph V) : Prop :=
  ∀ Y ⊆ W, Legal K Y → Legal H (X ∪ Y)

def ratio (K : Graph V) (W : Finset V) (t u : ℝ) : ℝ :=
  Sprinkle.Z K W t ∅ / Sprinkle.Z K W u ∅

def domain (H : Graph V) (W X : Finset V) :=
  W.powerset.powerset.filter (Allows H W X)

theorem self_mem (H : Graph V) (W X : Finset V) : residual H X W ∈ domain H W X := by
  refine mem_filter.mpr ⟨mem_powerset.mpr ?_,fun Y hy => (residual_legal hy).mp⟩
  intro E he
  obtain ⟨T,ht,rfl⟩ := mem_image.mp he
  exact mem_powerset.mpr (cut.mpr (mem_filter.mp ht).2)

theorem achieve (H : Graph V) (W X : Finset V) (t u : ℝ) :
    ∃ K ∈ domain H W X, ∀ A ∈ domain H W X, ratio A W t u ≤ ratio K W t u :=
  exists_max_image _ (fun K => ratio K W t u) ⟨_,self_mem _ _ _⟩

def value (H : Graph V) (W : Finset V) (t u : ℝ) (X : Finset V) :=
  ratio (achieve H W X t u).choose W t u

def lossAt (H : Graph V) (W : Finset V) (t u : ℝ) (X : Finset V) :=
  -Real.log (value H W t u X)

theorem attained (H : Graph V) (W X : Finset V) (t u : ℝ) :
    ∃ K, Allows H W X K ∧ ratio K W t u = value H W t u X :=
  ⟨_,(mem_filter.mp (achieve H W X t u).choose_spec.1).2,rfl⟩

theorem residual_Z (H : Graph V) (W X : Finset V) (t : ℝ) :
    Sprinkle.Z (residual H X W) W t ∅ = Sprinkle.Z H W t X := by
  rw [start,Sprinkle.Z]
  exact law_congr (fun Y hy => by simp [okay,residual_legal hy]) t

theorem lower (ha : Allows H W X K) (t u : ℝ) :
    ratio K W t u ≤ value H W t u X := by
  have hh : residual K ∅ W ∈ domain H W X := by
    refine mem_filter.mpr ⟨(mem_filter.mp (self_mem K W ∅)).1,fun Y hy hl => ha Y hy ?_⟩
    simpa using (residual_legal hy).mp hl
  have he := (achieve H W X t u).choose_spec.2 _ hh
  rw [ratio,residual_Z,residual_Z] at he
  exact he

theorem from_original (H : Graph V) (W X : Finset V) (t u : ℝ) :
    Sprinkle.Z H W t X / Sprinkle.Z H W u X ≤ value H W t u X := by
  have he := (achieve H W X t u).choose_spec.2 _ (self_mem H W X)
  rw [ratio,residual_Z,residual_Z] at he
  exact he

theorem continue_le (ha : Allows H W X K) (hY : Y ⊆ W) (t u : ℝ) :
    Sprinkle.Z K W t Y / Sprinkle.Z K W u Y ≤ value H W t u (X ∪ Y) := by
  have he : Allows H W (X ∪ Y) (residual K Y W) := by
    intro U hu hl
    rw [union_assoc]
    exact ha _ (union_subset hY hu) ((residual_legal hu).mp hl)
  simpa only [ratio,residual_Z] using lower he t u

theorem val_nn (ht : 0 ≤ t) (hu : 0 ≤ u) (H : Graph V) (W X : Finset V) :
    0 ≤ value H W t u X :=
  div_nonneg (Z_nonneg ht _ _ _) (Z_nonneg hu _ _ _)

theorem val_pos (ht : 0 ≤ t) (hu : 0 ≤ u) (hx : Legal H X) (W : Finset V) :
    0 < value H W t u X :=
  (div_pos (Z_pos ht hx W) (Z_pos hu hx W)).trans_le (from_original H W X t u)

theorem val_zero (hx : ¬Legal H X) (W : Finset V) (t u : ℝ) :
    value H W t u X = 0 := by
  obtain ⟨K,hK,he⟩ := attained H W X t u
  have hh : ¬ Legal K ∅ := fun h => hx (by simpa using hK _ (empty_subset _) h)
  rw [←he,ratio,Z_zero hh,zero_div]

theorem att_legal (ht : 0 ≤ t) (hu : 0 ≤ u) (hx : Legal H X)
    (he : ratio K W t u = value H W t u X) : Legal K ∅ := by
  by_contra h
  rw [ratio,Z_zero h,zero_div] at he
  exact (val_pos ht hu hx W).ne he

end
end Flagship.Containers.Routing.RatioBound
