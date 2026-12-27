import SplitSpreadFreq
import RepairPlan
import RepairDifference

/-!
# Mean internal edge cost over pure covers

Inside a fixed set, vertices omitted by the same cover have no edges
between them. Subtracting their incident edges therefore counts each
deleted unordered edge exactly once.
-/
namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open Dyad Dyad.Exact Dyad.Exact.Edit
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}
variable {W : Finset V} {H : Graph V} {w : V → ℝ} {T : ℝ}
variable {f : I → Finset V} {J : Finset I}

theorem sum_sdiff_freq (f : I → Finset V) (hj : 0 < (J.card:ℝ))
    (A : Finset V) (g : V → ℝ) :
    (∑ i ∈ J, ∑ u ∈ A \ f i, g u) =
      (J.card:ℝ) * ∑ u ∈ A, freq f J u * g u := by
  have eq (i : I) : A \ f i = A.filter fun u => u ∉ f i := by
    ext u
    simp
  simp only [eq,sum_filter]
  rw [sum_comm,Finset.mul_sum]
  refine sum_congr rfl fun u _ => ?_
  rw [←sum_filter,sum_const,nsmul_eq_mul,freq,omissions,←mul_assoc,
    mul_div_cancel₀ _ hj.ne']

/-- The ordered edge weight surviving on a cover is the initial weight
minus twice the weight directed from omitted vertices. -/
theorem links_on_cover {B : Finset V} (ho : Pure H W w T B) (A : Finset V) :
    links H w (A ∩ B) (A ∩ B) = links H w A A - 2 * links H w (A \ B) A := by
  have hv : links H w (A \ B) (A \ B) = 0 := by
    refine links_vanish w fun u hu v hv he => ?_
    obtain ⟨x,hx,hxb⟩ := touches.mp ho.2.2 _ he
    rcases mem_insert.mp hx with rfl|h
    · exact (mem_sdiff.mp hu).2 hxb
    exact (mem_sdiff.mp hv).2 ((mem_singleton.mp h) ▸ hxb)
  have hs : A \ B ⊆ A := sdiff_subset
  have hd : A \ (A \ B) = A ∩ B := by
    ext u
    simp
  have h₁ := links_off hs H w
  have h₂ := links_sub_right hs H w (A \ B)
  rw [hd,hv] at h₁ h₂
  linarith only [h₁,h₂]

/-- Averaging the ordered cost of edges with both ends covered needs
only the one-vertex omission frequencies. -/
theorem links_mean (ho : ∀ i, Pure H W w T (f i)) (hj : 0 < (J.card:ℝ))
    (A : Finset V) :
    (∑ i ∈ J, links H w (A ∩ f i) (A ∩ f i)) =
      (J.card:ℝ) * ∑ u ∈ A, w u * (1 - 2 * freq f J u) * deg H A w u := by
  simp only [fun i => links_on_cover (ho i) A, sum_sub_distrib, sum_const,
    nsmul_eq_mul, ← Finset.mul_sum]
  have h : (∑ i ∈ J, links H w (A \ f i) A) =
      (J.card:ℝ) * ∑ u ∈ A, freq f J u * (w u * deg H A w u) :=
    sum_sdiff_freq f hj A (fun u => w u * deg H A w u)
  rw [h, mul_left_comm 2 (J.card:ℝ), ← mul_sub, links, crossCost,
    Finset.mul_sum _ _ 2, ← sum_sub_distrib]
  congr 1
  refine sum_congr rfl fun u _ => ?_
  ring

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
