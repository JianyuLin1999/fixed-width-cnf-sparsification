import GateSaving

/-!
# The response inequality composes without accumulating loss
-/
namespace Flagship.Containers.Routing
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B : Graph V} {W S I Y C E F U R : Finset V} {v : V}
variable {q p t a e x y b d α β κ δ : ℝ} {k r l n : ℕ}
variable {m i j : ℕ} {X D Z : Finset V} {u : ℝ}

variable {L : ℕ → Finset V} {D : Finset ℕ} {σ : Finset ℕ → Prop} {o : ℕ → ℕ}
  {Q : ℕ → Finset V → Prop} {P : Finset V → Prop} {T : Finset V}
  {w : ℕ → ℝ} {J : ℕ → Finset V → Finset V} {F : Finset V → Finset V}

theorem Response.gate (h : ExchangeOn σ D) (hd : (D : Set ℕ).PairwiseDisjoint L)
    (h₁ : ∀ i ∈ D, Off (L i) (Q i))
    (h₂ : ∀ i ∈ D, ∀ {X Y}, X ⊆ Y → Q i Y → Q i X)
    (ha : 0 ≤ a) (hc : ∀ i ∈ D, Response W a (Q i) (L i)) :
    Response W a (circuitGate D σ Q) (D.biUnion L) := by
  unfold Response at hc
  choose! J hJ h₃ using hc
  have he (i) (hi : i ∈ D) := (hJ i hi).price ha W
  choose! w hw hp using he
  obtain ⟨o,hf,ho⟩ := choose_ranks D w
  refine ⟨_,cascade_sound h hf h₂ h₁ hJ,?_⟩
  refine (mul_le_mul_of_nonneg_left (gate_cost ha hd h₁ hJ hp σ o)
    (accept_nonneg ha W _)).trans ?_
  refine (rejected_saving ha h ho hw hf h₂ W).trans (gate_projection hd h₁ h ha ?_)
  intro i hi
  rw [blockPrice.save,hp i hi]
  exact h₃ i hi

theorem Response.leaf (v : V) (W : Finset V) (a : ℝ) :
    Response W a (fun X => v ∉ X) {v} := by
  let F := fun X : Finset V => ({v} : Finset V) ∩ X
  have he (X) : F X = ∅ ↔ v ∉ X := by
    by_cases hv : v ∈ X
    · have hh : v ∈ F X := mem_inter.mpr ⟨mem_singleton_self v,hv⟩
      exact iff_of_false (fun h => notMem_empty v (h ▸ hh)) (not_not.mpr hv)
    · simp [F,hv]
  refine ⟨F,⟨fun _ => inter_subset_right,?_,fun _ _ h => inter_subset_inter Subset.rfl h,he⟩,?_⟩
  · intro w hw X
    have hn : v ≠ w := Ne.symm (by simpa using hw)
    ext i
    by_cases hh : i = v <;> simp [hh,F,hn]
  have hh : (fun X => testFn (fun X => v ∉ X) X * countOn {v} X) = fun _ => 0 := by
    funext X
    by_cases hv : v ∈ X
    · simp [testFn,hv]
    · have ht := (he X).mpr hv
      simp [countOn,show ({v} : Finset V) ∩ X = ∅ from ht]
  rw [saving,hh,law_const,sub_zero]
  exact le_rfl

theorem Response.weaken (h : Response W a P U) (ha : 0 ≤ a)
    (hd : ∀ {X Y}, X ⊆ Y → P Y → P X) (hs : U ⊆ T) : Response W a P T := by
  obtain ⟨J,hJ,hm⟩ := h
  have hloc : Only T J := fun v hv X => hJ.localize v (fun hu => hv (hs hu)) X
  refine ⟨J,⟨hJ.inside,hloc,hJ.up,hJ.exactness⟩,hm.trans ?_⟩
  have hh : Monotone (fun X => countOn T X - countOn U X) := by
    have he (X : Finset V) : countOn T X - countOn U X = countOn (T \ U) X := by
      have hle := inter_subset_inter hs (Subset.rfl (s:=X))
      have hq : (T \ U) ∩ X = (T ∩ X) \ (U ∩ X) := by
        ext
        simp only [mem_sdiff,mem_inter]
        tauto
      rw [countOn,countOn,countOn,hq,card_sdiff_of_subset hle,Nat.cast_sub (card_le_card hle)]
    intro X Y hxy
    simp only [he]
    exact Nat.cast_le.mpr (card_le_card (inter_subset_inter Subset.rfl hxy))
  have hs' := saving_nonneg ha hd hh W
  rw [saving_sub] at hs'
  exact sub_nonneg.mp hs'


end
end Flagship.Containers.Routing
