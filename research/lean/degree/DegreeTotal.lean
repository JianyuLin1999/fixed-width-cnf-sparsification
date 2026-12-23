import DegreePotential

/-!
# Intervals charged to vertices and original long edges that leave the container
-/
namespace Flagship.Containers.Routing.Degree
open Finset Function Fragments
open scoped Classical
noncomputable section
open Decision
variable {V : Type*} [DecidableEq V] {H G L : Graph V} {W B X S E T C A : Finset V}
variable {P : Finset V → Prop} {q a b δ K D : ℝ} {m : ℕ}

def longEdges (H : Graph V) (m : ℕ) := largeAt (trim H) ∅ m

def allowance (H : Graph V) (m : ℕ) (q δ : ℝ) :=
  fund (12*m*q/δ) (longEdges H m) (fun _ => 4*q^m/δ)

theorem untrim (hs : Ready (trim H) q δ S C) : Ready H q δ S C := by
  intro B hb
  obtain ⟨G,hg,hp⟩ := hs B hb
  refine ⟨G,⟨?_,?_⟩,hp⟩
  · intro E he
    obtain ⟨U,hu,rfl⟩ := mem_image.mp he
    obtain ⟨hU,hB⟩ := mem_filter.mp hu
    obtain ⟨F,hf,hs⟩ := trim_cover H U hU
    have h₁ : F \ S ∈ residual (trim H) S B :=
      mem_image_of_mem (fun J => J \ S) (mem_filter.mpr ⟨hf,hs.trans hB⟩ :
        F ∈ induced (trim H) (S ∪ B))
    obtain ⟨I,hI,hi⟩ := hg.1 _ h₁
    exact ⟨I,hI,hi.trans (sdiff_subset_sdiff hs Subset.rfl)⟩
  · intro F hf
    obtain ⟨hn,E,he,hs⟩ := hg.2 _ hf
    obtain ⟨I,hI,rfl⟩ := mem_image.mp he
    have hi := mem_filter.mp hI
    exact ⟨hn,I \ S,mem_image_of_mem (fun J => J \ S)
      (mem_filter.mpr ⟨trim_subset _ hi.1,hi.2⟩ : I ∈ induced H (S ∪ B)),hs⟩

theorem total (hm : 0 < m) (hd : 0 < δ) (hd' : δ < 4)
    (hq : 0 < q) (hu : q ≤ 1) (hb : Based H W) :
    Partition (Legal H) (allowance H m q δ) (Ready H q δ) ∅ W := by
  have hp : ∀ I, Legal H I → Legal (trim H) I :=
    fun _ hi E he => hi E (trim_subset _ he)
  have ha : Accounts (trim H) W m q δ (allowance H m q δ) :=
    fund_pays (by positivity) Subset.rfl (fun _ _ => by positivity) le_rfl (fun _ _ => le_rfl) W
  refine iterate (fun _ _ hi hs => hi.mono hs)
    (fun E he hs => (hb E he).1.ne_empty (subset_empty.mp hs)) (empty_subset _) ?_
  intro S C _ hs hc hn
  exact ha.step hc hs hm hd hd' hq hu hp (mt untrim hn)

theorem allowance_eq (H : Graph V) (m : ℕ) (q δ : ℝ) (C : Finset V) :
    allowance H m q δ C = 12*m*q/δ * C.card +
      4*q^m/δ * (induced (longEdges H m) C).card := by
  rw [allowance,fund,sum_const,nsmul_eq_mul,mul_comm ((induced (longEdges H m) C).card:ℝ)]

end
end Flagship.Containers.Routing.Degree
