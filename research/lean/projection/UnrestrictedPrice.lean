import ArbitraryWidth

/-!
# An explicit clause lower bound when both width and witnesses are free
-/
namespace Robust.Wide
open Finset Filter Scale Typical Typical.Budget Typical.ProjectedDictionary Flagship.Projected Flagship.Grouping
open scoped Classical Topology
noncomputable section
variable {V : Type} {n k w p a u v : ℕ} {s x b δ : ℝ}


theorem square_cost (hd : 0 < δ) (hd' : δ ≤ 1/4) (hx : 1 ≤ x)
    (ha : a ≤ p) (hc : δ*basic n k x < (p:ℝ)*(n+a:ℝ)) :
    δ/2*n*Real.sqrt (x^(k-2)) < (p:ℝ) := by
  have hx' := zero_lt_one.trans_le hx
  have h₁ := Real.one_le_sqrt.mpr (one_le_pow₀ (n:=k-2) hx)
  have h₂ := Real.sq_sqrt (by positivity : 0 ≤ x^(k-2))
  by_contra! h
  have h₃ : (n+a:ℝ) ≤ 2*n*Real.sqrt (x^(k-2)) := by
    linarith only [show (a:ℝ) ≤ p by exact_mod_cast ha, h,
      mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (α:=ℝ) n),
      mul_le_mul_of_nonneg_right (show δ/2 ≤ 1 by linarith only [hd'])
        (by positivity : 0 ≤ (n:ℝ)*Real.sqrt (x^(k-2)))]
  apply hc.not_ge
  refine le_trans (mul_le_mul h h₃ (by positivity) (by positivity)) ?_
  rw [basic]
  linarith only [congrArg (fun y => δ*n^2*y) h₂]

variable {I : Type} {aux : I → Type} {H : Graph n k}

theorem Forces.free (h : Forces H s δ) (hd : 0 < δ) (hd' : δ ≤ 1/4)
    (hx : 1 ≤ level n s) (J : Finset I) (F : ∀ i, CNF (Fin n ⊕ aux i))
    (hM : (J.card:ℝ) ≤ Real.exp s) (e : ℝ) (he : e < 1-(n:ℝ)⁻¹)
    (herr : (distance (accepted J F) (solutions (edges n k) H) : ℝ) ≤ e*(solutions (edges n k) H).card) :
    ∃ i ∈ J, δ*basic n k (level n s) < (F i).card*(n+usable (F i):ℝ) ∧
      δ/2*n*Real.sqrt (level n s^(k-2)) < (F i).card := by
  let w := fun i => k+((F i).biUnion id).card
  have hw : ∀ i ∈ J, k ≤ w i := fun i _ => Nat.le_add_right _ _
  have hf : ∀ i ∈ J, Width (F i) (w i) := by
    intro i _ C hc
    have h' : C ⊆ (F i).biUnion id := fun _ hl => mem_biUnion.mpr ⟨C,hc,hl⟩
    exact (card_le_card h').trans (Nat.le_add_left _ _)
  obtain ⟨i,hi,_,ht⟩ := h J F hM w hw hf e he herr
  exact ⟨i,hi,ht,square_cost hd hd' hx ((usable_cap _).trans (Nat.sub_le _ _)) ht⟩

theorem unrestricted (hk : 2 ≤ k) :
    ∃ c δ : ℝ, 0 < c ∧ c ≤ 1 ∧ 0 < δ ∧
      ∀ᶠ n : ℕ in atTop, ∀ s : ℝ, 0 ≤ s → s ≤ c*n →
        ∃ H : Graph n k, Cube.Occurs H ∧
          ∀ {I : Type} {aux : I → Type} (J : Finset I) (F : ∀ i, CNF (Fin n ⊕ aux i)),
            (J.card:ℝ) ≤ Real.exp s → ∀ e : ℝ, e < 1-(n:ℝ)⁻¹ →
              (distance (accepted J F) (solutions (edges n k) H) : ℝ) ≤
                e*(solutions (edges n k) H).card →
              ∃ i ∈ J, δ*basic n k (level n s) < (F i).card*(n+usable (F i):ℝ) ∧
                δ/2*n*Real.sqrt (level n s^(k-2)) < (F i).card := by
  obtain ⟨c,b,hc,hc',hb,hb',h⟩ := two_prices hk
  refine ⟨c,b,hc,hc',hb,?_⟩
  filter_upwards [h] with n hn
  intro s hs hs'
  obtain ⟨hx,H,hH,ht⟩ := hn s hs hs'
  exact ⟨H,hH,fun J F => ht.free hb hb' hx J F⟩

end
end Robust.Wide
