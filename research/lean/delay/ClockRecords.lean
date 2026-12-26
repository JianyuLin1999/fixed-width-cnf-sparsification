import ClockBoundary

/-!
# Counting the two records with vertex-dependent charges
-/
namespace Flagship.Containers.Routing.Vertex
open Finset Function Fragments Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} {I : Type v} {J : Finset I}
variable {H G K : Graph V} {W X Y Z U S F E B R A : Finset V} {i : V}
variable {f g h l : Finset V → ℝ} {P p a b c d α β γ : V → ℝ}
variable {q t s x y z w u₀ ρ ℓ δ η : ℝ} {j k r m n : ℕ}
open Erasure (IdealOn Inside)

open Erasure (Frontier Record records record_iff source target pinned_nn
  record_exists boundary output output_mem target_value output_fiber)
variable [DecidableEq V]

theorem source_cost (hr : ranked G W k) (hx : Legal G X) (hq : ∀ F, 0 ≤ l F) :
    (∑ F ∈ big G k X, l F) ≤
      ∑ d ∈ records W G k, l d.2.1 * source G d X := by
  let r := records W G k
  let g := fun d : Record V => d.2.1
  let b := fun d : Record V => l d.2.1 * source G d X
  have hn (d : Record V) : 0 ≤ b d :=
    mul_nonneg (hq _) (pinned_nn _ _ _ _ _)
  have hm : ∀ d ∈ r, g d ∈ W.powerset := by
    rintro ⟨i,F,E⟩ hd
    exact mem_powerset.mpr (record_iff.mp hd).2.1
  have hw : big G k X ⊆ W.powerset := by
    intro F hf
    obtain ⟨E,he,rfl⟩ := (lives (big_live hf)).1
    exact mem_powerset.mpr (sdiff_subset.trans (hr _ he).2.1)
  rw [←sum_fiberwise_of_maps_to hm b]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hw (f:=fun F =>
    ∑ d ∈ r with g d = F, b d) (fun _ _ _ => sum_nonneg (fun d _ => hn d)))
  apply sum_le_sum
  intro F hf
  obtain ⟨d,hd,he,h₁⟩ := record_exists hr hx hf
  have hl := single_le_sum (f:=b) (s:=r.filter (fun d => g d = F))
    (fun d _ => hn d) (mem_filter.mpr ⟨hd,he⟩)
  simpa only [show b d = l F by simp [b,he,h₁]] using hl

theorem source_sum (ht : Chosen W P p K f) (hg : Frontier W K G k)
    (ha : 0 ≺ a) (ha' : a ≺ p) (hl : ∀ F, 0 ≤ l F) :
    ex W a (red W p a f) (fun X => ∑ F ∈ big G k X, l F) ≤
      ∑ d ∈ records W G k,
        l d.2.1 * ex W a (red W p a f) (source G d) := by
  have hs := Split.rem ht.prob.small ha ha'
  have hd := ht.prob.red ha ha'
  have hi : Inside W K (red W p a f) := hs.inside ht.toTrial
  have hu := hd.le (g:=fun X => ∑ F ∈ big G k X, l F)
    (h:=fun X => ∑ d ∈ records W G k, l d.2.1 * source G d X)
    (fun X hx hm => source_cost hg.rank (hg.safe ht.ideal (hi X hx hm)) hl)
  simpa only [ex_sum,ex_scale] using hu

theorem target_charge (ht : Frontier W K G k) (hk : IdealOn W K)
    (hp : 0 ≤ P) (Y : Finset V) :
    (∑ d ∈ records W G k, P d.1 * target G d Y) ≤
      (2:ℝ)^k * ∑ i ∈ boundary W K Y, P i := by
  have hl : Set.MapsTo (fun d : Record V => d.1)
      ↑(output W G k Y) ↑(boundary W K Y) := by
    rintro ⟨i,F,E⟩ hd
    obtain ⟨hr,ho⟩ := output_mem.mp hd
    exact (ho.block ht hk hr).1
  have he : (∑ d ∈ records W G k, P d.1 * target G d Y) =
      ∑ d ∈ output W G k Y, P d.1 := by
    unfold output
    rw [sum_filter]
    apply sum_congr rfl
    rintro ⟨i,F,E⟩ hd
    rw [target_value hd Y]
    split <;> simp
  rw [he,←sum_fiberwise_of_maps_to hl (fun d => P d.1),mul_sum]
  apply sum_le_sum
  intro i _
  refine le_trans (le_of_eq (sum_congr rfl (g:=fun _ => P i) ?_)) ?_
  · intro d hd
    exact congrArg P (mem_filter.mp hd).2
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast output_fiber ht hk i Y) (hp i)

theorem target_sum (ht : Frontier W K G k) (hk : IdealOn W K) (hf : Density W p f)
    (hp : 0 ≤ P) :
    (∑ d ∈ records W G k, P d.1 * ex W p f (target G d)) ≤
      (2:ℝ)^k * ex W p f (fun X => ∑ i ∈ boundary W K X, P i) := by
  have hh := hf.le
    (g:=fun X => ∑ d ∈ records W G k, P d.1 * target G d X)
    (h:=fun X => (2:ℝ)^k * ∑ i ∈ boundary W K X, P i)
    (fun X _ _ => target_charge ht hk hp X)
  simpa only [ex_sum,ex_scale] using hh

end
end Flagship.Containers.Routing.Vertex
