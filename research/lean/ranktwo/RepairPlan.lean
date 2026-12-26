import RepairSkew

/-!
# Edits by vertex erasure, separation, edge changes and block balance
-/
namespace Flagship.Containers.Routing.Precision.Dyad.Exact.Edit
open Finset Function Fragments Profile Pivotal Real Gap
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H G : Graph V}
variable {W U X Y Z S A B C D E F R P Q : Finset V}
variable {v i j l : V} {w : V → ℝ} {f g : Finset V → ℝ}
variable {a b c d e h k m p q r s t u x y z L θ δ T K ε η μ τ : ℝ}

def Free (H : Graph V) (A : Finset V) := ∀ i ∈ A, ({i} : Finset V) ∉ H

omit [DecidableEq V] in
theorem Free.sub (h : Free H B) (hs : A ⊆ B) : Free H A := fun i hi => h i (hs hi)

inductive Layout (H : Graph V) (w : V → ℝ) : Finset V → ℝ → Prop
  | clear (A : Finset V) (hf : Free H A) : Layout H w A (links H w A A)
  | block (A B : Finset V) (hd : Disjoint A B) (hf : Free H (A ∪ B)) :
      Layout H w (A ∪ B) (offer H w A B)
  | join {A B : Finset V} {a b : ℝ} (hd : Disjoint A B) (p : Layout H w A a) (q : Layout H w B b) :
      Layout H w (A ∪ B) (a+b+2*links H w A B)
  | erase (A : Finset V) {B : Finset V} {b : ℝ} (hd : Disjoint A B) (p : Layout H w B b) :
      Layout H w (A ∪ B) (vol w A + b)

theorem Layout.nn (p : Layout H w W e) (hw : ∀ i, 0 < w i) : 0 ≤ e := by
  induction p with
  | clear => exact links_nn hw _ _ _
  | block => exact offer_nn hw _ _ _
  | join _ _ _ ha hb =>
    exact add_nonneg (add_nonneg ha hb) (mul_nonneg (by norm_num) (links_nn hw _ _ _))
  | erase _ _ _ hb => exact add_nonneg (vol_nn hw _) hb

theorem Layout.zero (H : Graph V) (w : V → ℝ) : Layout H w ∅ 0 := by
  simpa only [links_empty] using (Layout.clear (H:=H) (w:=w) ∅ (by simp [Free]))

theorem Layout.all (H : Graph V) (w : V → ℝ) (A : Finset V) : Layout H w A (vol w A) := by
  simpa using (Layout.erase A (disjoint_empty_right _) (Layout.zero H w))

def rho (H : Graph V) (w : V → ℝ) (W : Finset V) := sInf {e | Layout H w W e}

theorem Layout.bound (p : Layout H w W e) (hw : ∀ i, 0 < w i) : rho H w W ≤ e :=
  csInf_le (show BddBelow {c | Layout H w W c} from ⟨0, fun _ h => Layout.nn h hw⟩) p

theorem rho_ge (h : ∀ e, Layout H w W e → c ≤ e) : c ≤ rho H w W :=
  le_csInf (show {e | Layout H w W e}.Nonempty from ⟨_, Layout.all _ _ _⟩) h

theorem rho_nn (hw : ∀ i, 0 < w i) (H : Graph V) (W : Finset V) : 0 ≤ rho H w W :=
  rho_ge fun _ h => h.nn hw

theorem rho_erase (hw : ∀ i, 0 < w i) (H : Graph V) (hs : A ⊆ W) :
    rho H w W - rho H w (W \ A) ≤ vol w A := by
  rw [sub_le_comm]
  refine rho_ge fun e h => sub_le_iff_le_add'.mpr ?_
  have hu := (Layout.erase A disjoint_sdiff_self_right h).bound hw
  rwa [union_sdiff_of_subset hs] at hu

theorem rho_join (hw : ∀ i, 0 < w i) (H : Graph V) (hs : A ⊆ W) :
    rho H w W ≤ rho H w A + rho H w (W \ A) + 2*links H w A (W \ A) := by
  rw [←sub_le_iff_le_add,←sub_le_iff_le_add]
  refine rho_ge fun a ha => ?_
  rw [sub_le_comm]
  refine rho_ge fun b hb => ?_
  have hu := (Layout.join disjoint_sdiff_self_right ha hb).bound hw
  rw [union_sdiff_of_subset hs] at hu
  linarith only [hu]

end
end Flagship.Containers.Routing.Precision.Dyad.Exact.Edit
