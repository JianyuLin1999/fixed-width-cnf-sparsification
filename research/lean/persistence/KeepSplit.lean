import KeepSwap

/-!
# Factorization of the thinning weight
-/
namespace Flagship.Containers.Routing.Persistence
open Finset Function Fragments Shadow Pivotal
open Rounding (weight mean product Valid)
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A C G B : Graph V}
variable {W X Y Z E F S T P R D U J : Finset V} {v u i : V}
variable {a t x c y d : ℝ} {k n m r l j : ℕ}
variable {z q p h : V → ℝ} {b : Finset V → ℝ} {f : V → V}

theorem split_weight (hs : S ⊆ Z) (hf : F ⊆ S) (hr : R ⊆ Z \ S) (p : V → ℝ) :
    product p F * weight p (Z \ F) R = weight p S F * weight p (Z \ S) R := by
  have he : (Z \ F) \ R = (S \ F) ∪ ((Z \ S) \ R) := by
    ext v
    simp only [mem_sdiff,mem_union]
    have h₁ : v ∈ S → v ∈ Z := fun hv => hs hv
    have h₂ : v ∈ F → v ∈ S := fun hv => hf hv
    have h₃ : v ∈ R → v ∉ S := fun hv => (mem_sdiff.mp (hr hv)).2
    tauto
  have hd : Disjoint (S \ F) ((Z \ S) \ R) :=
    disjoint_left.mpr fun _ hv hw => (mem_sdiff.mp (mem_sdiff.mp hw).1).2 (mem_sdiff.mp hv).1
  unfold product weight
  rw [he,prod_union hd]
  ring

def spare (H : Graph V) (Z : Finset V) := Z \ core H Z

def hit (H : Graph V) (p : V → ℝ) (Z : Finset V) :=
  mean (spare H Z) p (fun R => if Legal H (Z \ R) then 0 else 1)

def stay (H : Graph V) (p : V → ℝ) (Y F : Finset V) :=
  mean Y p (fun R => if F ∈ live H (Y \ R) then 1 else 0)

theorem avoid_spare (hy : Legal H Y) (hf : F ∈ live H Y) (p : V → ℝ) :
    stay H p Y F = ∑ R ∈ (spare H (Y ∪ F)).powerset,
      weight p Y R * (if Legal H ((Y ∪ F) \ R) then 0 else 1) := by
  have hs := (enter hy hf).2.2
  have hd : spare H (Y ∪ F) ⊆ Y := fun _ hv =>
    (mem_union.mp (mem_sdiff.mp hv).1).resolve_right (fun h => (mem_sdiff.mp hv).2 (hs h))
  unfold stay mean
  refine Eq.trans (sum_congr rfl (g:=fun R => weight p Y R *
    (if Legal H ((Y ∪ F) \ R) then (0:ℝ) else 1)) ?_) ?_
  · intro R hr
    simp only [survives hy hf (mem_powerset.mp hr),ite_not]
  symm
  refine sum_subset (powerset_mono.mpr hd) ?_
  intro R hr hR
  have hl : Legal H ((Y ∪ F) \ R) := by
    by_contra hh
    exact hR (mem_powerset.mpr (fun _ hv => mem_sdiff.mpr
      ⟨mem_union_left _ (mem_powerset.mp hr hv),disjoint_left.mp (disjoint_core hh) hv⟩))
  simp [hl]

theorem split (hy : Legal H Y) (hf : F ∈ live H Y) (p : V → ℝ) :
    product p F * stay H p Y F = weight p (core H (Y ∪ F)) F * hit H p (Y ∪ F) := by
  obtain ⟨hd,_,hs⟩ := enter hy hf
  rw [avoid_spare hy hf,hit,mean,mul_sum,mul_sum]
  refine sum_congr rfl fun R hr => ?_
  have he := split_weight (core_sub H _) hs (mem_powerset.mp hr) p
  rw [union_sdiff_cancel_right hd] at he
  rw [←mul_assoc,he,mul_assoc,spare]

end
end Flagship.Containers.Routing.Persistence
