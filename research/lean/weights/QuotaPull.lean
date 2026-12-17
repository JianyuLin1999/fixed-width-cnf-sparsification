import QuotaBundle

/-!
# From a label cover to an integral cover of the actual edges
-/
namespace Flagship.Containers.Routing.Profile
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V I J : Type*} [DecidableEq V] [DecidableEq I] [DecidableEq J]
variable {H G A K : Graph V} {W U X Y S F E D B Z : Finset V} {v : V}
variable {w : V → ℝ} {f g : Finset V → ℝ} {a b c t u q p x y z δ L r₀ T : ℝ}
variable {i j k d m n l h r : ℕ} {π : V → I} {P : I → V → Prop}
variable {labels : Finset J} {Outer : Graph J} {cost : J → ℝ} {source : Finset V → Finset J}
variable {keys : Finset I} {pool : I → Finset V} {tags : I → Finset J}
variable {emit : I → Finset V → Finset J} {o e₀ : I} {σ : J → I} {ρ : J → Graph V}
variable {area : J → Finset V} {C : Graph J}

theorem two_bills (hq : 0 ≤ q) (A G : Graph V) :
    bill q (A ∪ G) ≤ bill q A + bill q G := by
  rw [bill_sum,bill_sum,bill_sum,←sum_union_inter]
  exact le_add_of_nonneg_right (sum_nonneg fun _ _ => by positivity)

theorem gather (hq : 0 ≤ q)
    (h : ∀ S ∈ C, S.Nonempty ∧ Recipe q ρ area cost S) :
    ∃ G : Graph V, bill q G ≤ Fragments.price cost C ∧
      (∀ F ∈ G, F.Nonempty) ∧
      ∀ E, (∃ S ∈ C, Includes ρ S E) → ∃ F ∈ G, F ⊆ E := by
  induction C using Finset.induction_on with
  | empty => exact ⟨∅,by simp [bill_sum,Fragments.price]⟩
  | @insert S C hs ih =>
    obtain ⟨hn,hi⟩ := h _ (mem_insert_self ..)
    obtain ⟨A,ha,h₁,h₂⟩ := bundle hq hi
    obtain ⟨G,hg,h₃,h₄⟩ := ih (fun _ he => h _ (mem_insert_of_mem he))
    refine ⟨A ∪ G,?_,?_,?_⟩
    · rw [Fragments.price,sum_insert hs]
      exact (two_bills hq A G).trans (add_le_add ha hg)
    · intro F hf
      exact (mem_union.mp hf).elim (fun he => (h₁ _ he).1 hn) (h₃ F)
    · rintro E ⟨T,ht,he⟩
      rcases mem_insert.mp ht with rfl|ht
      · obtain ⟨F,hf,hF⟩ := h₂ E he
        exact ⟨F,mem_union_left _ hf,hF⟩
      · obtain ⟨F,hf,hF⟩ := h₄ E ⟨T,ht,he⟩
        exact ⟨F,mem_union_right _ hf,hF⟩

def Rewrite (H : Graph V) (Outer : Graph J) (q : ℝ) (cost : J → ℝ)
    (area : J → Finset V) (ρ : J → Graph V) : Prop :=
  (∀ S ∈ Outer, Recipe q ρ area cost S) ∧
    ∀ E ∈ H, ∃ S ∈ Outer, Includes ρ S E

theorem pull (hq : 0 ≤ q) (h : Rewrite H Outer q cost area ρ) (hc : Covers C Outer) :
    ∃ G, Covers G H ∧ bill q G ≤ Fragments.price cost C := by
  have hh (S) (hs : S ∈ C) : S.Nonempty ∧ Recipe q ρ area cost S := by
    obtain ⟨hn,T,ht,he⟩ := hc.2 S hs
    have hi := h.1 T ht
    exact ⟨hn,fun _ hv => hi.1 _ (he hv),fun _ hv _ hu => hi.2 _ (he hv) _ (he hu)⟩
  obtain ⟨G,hg,hn,hi⟩ := gather hq hh
  refine ⟨G.filter (fun F => ∃ E ∈ H, F ⊆ E),⟨?_,?_⟩,?_⟩
  · intro E he
    obtain ⟨T,ht,ht'⟩ := h.2 E he
    obtain ⟨S,hs,hs'⟩ := hc.1 T ht
    obtain ⟨F,hf,hf'⟩ := hi E ⟨S,hs,fun _ hv => ht' _ (hs' hv)⟩
    exact ⟨F,mem_filter.mpr ⟨hf,E,he,hf'⟩,hf'⟩
  · intro F hf
    exact ⟨hn _ (mem_filter.mp hf).1,(mem_filter.mp hf).2⟩
  · apply le_trans _ hg
    rw [bill_sum,bill_sum]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)

end
end Flagship.Containers.Routing.Profile
