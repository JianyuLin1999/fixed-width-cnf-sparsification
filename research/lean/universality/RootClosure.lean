import RootTouched

/-!
# Closing the union without reselecting the vertices
-/
namespace Flagship.Containers.Routing.Universality.Pivot
open Finset Function Filter
open scoped Classical Topology
noncomputable section
variable {n m k i j d b l r t h D Δ s : ℕ} {p q a u x y w z ρ ε α η γ : ℝ}

variable {C A B F G H : Host n} {S T E U W P : Finset (Fin n)} {v w' : Fin n} {J : Host m}
variable {f g : Fin n → Fin m}

open Sprinkle
variable {ω : ℝ}

variable {K L M c : ℕ} {X Y Z : Finset (Fin n)} {e e' : Fin n → Fin n}
variable {R Q : Finset (Fin n → Fin n)} {o v' r' t' : Fin n}

variable {B₁ B₂ B₃ : Finset (Patch n)} {b₁ b₂ : Patch n}
variable {𝒯 : Finset (Finset (Fin n))}

theorem priced_few (hn : 0 < n) (hu : 1 ≤ ω) (hl : (n:ℝ) ≤ ω^L)
    (hs : Sufficient F ω p) (he : F.Nonempty)
    (ht : L*(vertices F ∩ W).card ≤ F.card) :
    (ω^7)^F.card ≤ shapeMass (vertices F \ W) F p := by
  have h₁ : (n:ℝ)^(vertices F ∩ W).card ≤ ω^F.card :=
    (pow_le_pow_left₀ (by positivity) hl _).trans (by rw [←pow_mul];exact pow_le_pow_right₀ hu ht)
  have h₂ := hs F Subset.rfl he
  conv_rhs at h₂ => rw [←card_sdiff_add_card_inter (vertices F) W,pow_add]
  have h₃ : 0 < (n:ℝ)^(vertices F ∩ W).card := by positivity
  apply le_of_mul_le_mul_left _ h₃
  refine (mul_le_mul_of_nonneg_right h₁ (pow_nonneg (pow_nonneg (by linarith : 0 ≤ ω) 7) _)).trans ?_
  rw [←mul_pow,show ω*ω^7=ω^8 by ring,shapeMass]
  have : 0 < ω := by linarith
  exact (le_mul_of_one_le_left (by positivity) (by exact_mod_cast hn : 1 ≤ (n:ℝ))).trans
    (h₂.trans (le_of_eq (by ring)))

theorem Roster.closed_piece (hr : Roster H G X Y K D ω p B₁)
    (hn : 0 < n) (hu : 1 ≤ ω) (hl : (n:ℝ) ≤ ω^L)
    (hh : H ⊆ pairs n) (hs : Sufficient H ω p) (hd : 4*L*K ≤ D)
    (hf : F ⊆ H) (hw : Whole F) (he : externalTo F (B₁.biUnion Patch.zone)) :
    (ω^7)^F.card ≤ shapeMass (vertices F \ B₁.biUnion Patch.zone) F p := by
  by_cases h : 1 < (touched B₁ F).card
  · exact priced_few hn hu hl (fun _ h => hs _ (h.trans hf)) hw.1
      (hr.sparse_touches hf hh hw hd h)
  by_cases h₀ : (touched B₁ F).Nonempty
  swap
  · have h₁ := hr.touched_size F
    rw [not_nonempty_iff_eq_empty.mp h₀,card_empty,zero_mul] at h₁
    exact priced_few (L:=L) hn hu hl (fun _ h => hs _ (h.trans hf)) hw.1
      (by rw [Nat.eq_zero_of_le_zero h₁,mul_zero];omega)
  obtain ⟨b,hb⟩ := h₀
  have h₁ := (mem_filter.mp hb).1
  have h₂ : b.zone ⊆ B₁.biUnion Patch.zone := fun _ hv => mem_biUnion.mpr ⟨b,h₁,hv⟩
  have h₃ : vertices F \ B₁.biUnion Patch.zone = vertices F \ b.zone := by
    apply sdiff_eq_sdiff_iff_inter_eq_inter.mpr
    refine Subset.antisymm ?_ (inter_subset_inter Subset.rfl h₂)
    intro v hv
    obtain ⟨b',hb',hv'⟩ := touched_witness hv
    rw [card_le_one.mp (le_of_not_gt h) _ hb' _ hb] at hv'
    exact mem_inter.mpr ⟨(mem_inter.mp hv).1,hv'⟩
  rw [h₃]
  exact (hr.valid _ h₁).shut _ hf (fun E hE he' => he E hE (he'.trans h₂))

theorem Roster.closed (hr : Roster H G X Y K D ω p B₁)
    (hn : 0 < n) (hu : 1 ≤ ω) (hp : 0 < p) (hl : (n:ℝ) ≤ ω^L)
    (hh : H ⊆ pairs n) (hs : Sufficient H ω p) (hd : 4*L*K ≤ D) :
    closedZone H ω p (B₁.biUnion Patch.zone) := by
  intro F hf he
  by_cases h : F.Nonempty
  swap
  · rw [not_nonempty_iff_eq_empty.mp h];simp [shapeMass,vertices]
  have hx := has_parts h
  clear h
  generalize parts F = k at hx
  induction hx with
  | one hw => exact hr.closed_piece hn hu hl hh hs hd hf hw he
  | @join A B i j _ _ ha ih ij =>
    obtain ⟨h₁,h₂⟩ := union_subset_iff.mp hf
    have h₃ := ih h₁ (fun _ h => he _ (mem_union_left _ h))
    have h₄ := ij h₂ (fun _ h => he _ (mem_union_right _ h))
    have h₅ : Disjoint (vertices A \ B₁.biUnion Patch.zone) (vertices B \ B₁.biUnion Patch.zone) :=
      ha.mono sdiff_subset sdiff_subset
    have h₆ : 0 < ω := by linarith
    unfold shapeMass at *
    rw [union_vertices,union_sdiff_distrib,card_union_of_disjoint h₅,
      card_union_of_disjoint (no_common ha (h₁.trans hh)),pow_add,pow_add,pow_add,
      mul_mul_mul_comm ((n:ℝ)^_)]
    exact mul_le_mul h₃ h₄ (by positivity) (by positivity)

end
end Flagship.Containers.Routing.Universality.Pivot
