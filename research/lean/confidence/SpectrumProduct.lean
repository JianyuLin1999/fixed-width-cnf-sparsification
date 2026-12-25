import SpectrumCompose

/-!
# Supermultiplicativity, monotonicity, and the independent-edge lower bound
-/
namespace Flagship.Containers.Routing.Precision.Spectrum
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v} [DecidableEq I]
variable {H G A K : Graph V} {W U X Y S F E D B Z : Finset V} {v₀ : V}
variable {w : V → ℝ} {a b c t s p q x y z δ L T ε R η M : ℝ}
variable {i j k d m n h r : ℕ}

theorem product (hr : 1 ≤ r) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    index r a * index r b ≤ index r (a+b) := by
  obtain ⟨W,H,w,f,hw,hH,hc,hi,hp⟩ := one_system (realize hr ha)
  obtain ⟨U,G,u,g,hu,hG,hd,hj,hq⟩ := one_system (realize hr hb)
  let e : Row (index r a) ↪ Row (index r a) ⊕ Row (index r b) := Embedding.inl
  let d : Row (index r b) ↪ Row (index r a) ⊕ Row (index r b) := Embedding.inr
  let z := Sum.elim w u
  have hz : ∀ v, 0 < z v := by rintro (i|j); exact hw i; exact hu j
  have he (v) : z (e v) = w v := rfl
  have hd' (v) : z (d v) = u v := rfl
  have h₀ := rename_rank hH e
  have h₁ := rename_rank hG d
  have h₂ := disjoint_cost h₀.base h₁.base (separate_sides W U)
    (rename_cost hc he hz hH.base) (rename_cost hd hd' hz hG.base) hz
  let E := (Fintype.equivFin (Fin (index r a) × Fin (index r b))).symm
  have h₃ := contains hz (disjoint_rank h₀ h₁) h₂ ((prod_inj hi hj).comp E.injective)
    (fun i => ((hp (E i).1).rename e he).combine ((hq (E i).2).rename d hd')
      (separate_sides W U))
  simpa using h₃

theorem index_mono (hr : 1 ≤ r) (ha : 0 ≤ a) (hab : a ≤ b) :
    index r a ≤ index r b := by
  have hc := sub_nonneg.mpr hab
  have h := (Nat.le_mul_of_pos_right (index r a) (index_pos hr hc)).trans
    (product hr ha hc)
  rwa [add_sub_cancel] at h

theorem unit (hr : 1 ≤ r) : r ≤ index r 1 := by
  let H : Graph (Fin r) := {univ}
  have h₀ : ranked H univ r := by
    intro E he
    obtain rfl := mem_singleton.mp he
    exact ⟨⟨⟨0,hr⟩,mem_univ _⟩,Subset.rfl,by simp⟩
  have h₁ : Costly H (fun _ => 1) 1 := by
    intro G hg
    obtain ⟨F,hf,_⟩ := hg.1 _ (mem_singleton_self _)
    simpa [Fragments.price] using (show (1:ℝ) ≤ (G.card:ℝ) by
      exact_mod_cast (card_pos.mpr ⟨_,hf⟩ : 0 < G.card))
  refine contains (fun _ => one_pos) h₀ h₁ (f:=fun i : Fin r => {i})
    (by intro i j he; simpa using he) ?_
  intro i
  refine ⟨subset_univ _,by simp,touches.mpr ?_⟩
  intro E he
  obtain rfl := mem_singleton.mp he
  exact ⟨i,mem_univ _,mem_singleton_self _⟩

theorem powers (hr : 1 ≤ r) (hm : (m:ℝ) ≤ T) : r^m ≤ index r T := by
  suffices h : r^m ≤ index r m from h.trans (index_mono hr (Nat.cast_nonneg _) hm)
  clear hm
  induction m with
  | zero => simpa using index_pos hr (le_refl (0:ℝ))
  | succ m ih =>
    rw [pow_succ,Nat.cast_succ]
    exact (Nat.mul_le_mul ih (unit hr)).trans (product hr (Nat.cast_nonneg _) zero_le_one)

end
end Flagship.Containers.Routing.Precision.Spectrum
