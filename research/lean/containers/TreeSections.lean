import TreeCombine

/-!
# The sharp comparison survives arbitrary restrictions of the tree
-/
namespace Flagship.Containers.Routing
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B : Graph V} {W S I Y C E F U R : Finset V} {v : V}
variable {q p t a e x y b d α β κ δ : ℝ} {k r l n : ℕ}
variable {m i j : ℕ} {X D Z : Finset V} {u : ℝ}

variable {P Q : Finset V → Prop} {c z w g h α' β' : ℝ} {T : Finset V} {s : ℕ}

theorem TreePrice.any (hP : TreePrice P U W r q a) (hQ : TreePrice Q T W s q a)
    (hd : Disjoint U T) (hu : Off U P) (ht : Off T Q)
    (hr : 0 < r) (hs : 0 < s) (ha : 0 ≤ a) (hq : 0 ≤ q) :
    TreePrice (fun X => P X ∨ Q X) (U ∪ T) W (r+s) q a := by
  obtain ⟨A,hA,h₁,hp⟩ := hP
  obtain ⟨B,hB,h₂,hq'⟩ := hQ
  obtain ⟨G,hg,hl,hu₁,hu₂,hpr⟩ := cheapest_pair hA hB hd q
  refine ⟨G,hg,fun X hx h => (hl X h).imp (h₁ X hx) (h₂ X hx),?_⟩
  have hv : 0 ≤ a/q := by positivity
  have hm := rate_merge hr hs hv (bill_pos hq A) (bill_pos hq B) hu₁ hu₂ hpr
  have h₀ := chance_nn (mul_nonneg (rate_nn hr hv) (bill_pos hq A))
  have h₀' := chance_nn (mul_nonneg (rate_nn hs hv) (bill_pos hq B))
  have hp' : chance (rateCurve r (a/q)*bill q A) ≤ 1-accept W a P := sub_le_sub_left hp 1
  have hh : chance (rateCurve s (a/q)*bill q B) ≤ 1-accept W a Q := sub_le_sub_left hq' 1
  have he := (hm.trans (mul_le_mul hp' hh h₀' (h₀.trans hp'))).trans_eq (off_add hd hu ht W a).symm
  unfold chance at he
  linarith

theorem ReadTree.sections (h : ReadTree P U r)
    (hS : P S) (ha : 0 ≤ a) (hq : 0 < q) (W : Finset V) :
    TreePrice (fun X => P (S ∪ X)) U W r q a := by
  induction h with
  | leaf => exact tree_leaf hS hq
  | both hp hq' hd ih jh =>
    exact TreePrice.both (ih hS.1) (jh hS.2) hd (hp.outside.extend S)
      (hq'.outside.extend S) hp.bound hq'.bound ha hq.le
  | @any P Q U T r s hp hq' hd ih jh =>
    by_cases h₁ : P S
    · by_cases h₂ : Q S
      · exact TreePrice.any (ih h₁) (jh h₂) hd (hp.outside.extend S)
          (hq'.outside.extend S) hp.bound hq'.bound ha hq.le
      refine (ih h₁).weaken subset_union_left ?_ hp.bound (by omega) ha hq.le
      intro X _
      exact ⟨Or.inl,fun h => h.resolve_right (fun he => h₂ (hq'.down he subset_union_left))⟩
    refine (jh (hS.resolve_left h₁)).weaken subset_union_right ?_ hq'.bound (by omega) ha hq.le
    intro X _
    exact ⟨Or.inr,fun h => h.resolve_left (fun he => h₁ (hp.down he subset_union_left))⟩



end
end Flagship.Containers.Routing
