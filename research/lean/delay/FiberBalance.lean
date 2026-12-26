import FiberBuying

/-!
# Trading part of the price for a discount on one side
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

theorem trade (hb : Based H (A ∪ B)) (hh : Heavy q T H) (hq : 0 ≤ q)
    (hd : 0 < δ) (hu : δ < 1) :
    Vertex.Lower (tagCost A q (δ*q)) (T - q*((1-δ)*B.card)) H := by
  intro G hg
  have he (X : Finset V) : T ≤ q*(B \ X).card +
      ∑ F ∈ G, if F \ A ⊆ X then q^F.card else 0 := by
    rw [←sum_filter]
    apply with_pins (W:=A ∪ X) hh hq
    · intro E hE hs
      obtain ⟨F,hf,hu⟩ := hg.1 E hE
      exact ⟨F,mem_filter.mpr ⟨hf,cut.mpr (hu.trans hs)⟩,(hg.2 F hf).1,hu⟩
    intro E hE hs
    obtain ⟨v,hv,hn⟩ := not_subset.mp hs
    obtain ⟨ha,hx⟩ := not_or.mp (mt mem_union.mpr hn)
    exact ⟨v,mem_sdiff.mpr ⟨(mem_union.mp ((hb _ hE).2 hv)).resolve_left ha,hx⟩,hv⟩
  have hc := Vertex.avg_below (W:=B) (strict_ray hd).le (ray_lt hu).le (fun X _ => he X)
  rw [Vertex.avg_plus,Vertex.avg_scale,kept_mean,ticket_mean (on_cover hb hg)] at hc
  exact sub_le_iff_le_add'.mpr hc

def remainder (W A B : Finset V) (q T δ : ℝ) :=
  max 0 (T - q*(W \ (A ∪ B)).card - q*((1-δ)*B.card))

theorem discounted (hr : ranked H W r) (hh : Heavy q T H) (hq : 0 ≤ q)
    (hd : 0 < δ) (hu : δ < 1) (A B : Finset V) :
    Vertex.Lower (tagCost A q (δ*q)) (remainder W A B q T δ) (induced H (A ∪ B)) := by
  intro G hg
  apply max_le
  · exact sum_nonneg fun _ _ => tagCost_nn hq (mul_nonneg hd.le hq) A _
  exact trade (restrict_rank hr (A ∪ B)).base (restrict_heavy hr.base hh hq (A ∪ B))
    hq hd hu _ hg

end
end Flagship.Containers.Routing.Fibers
