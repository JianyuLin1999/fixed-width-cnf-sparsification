import NineRule

/-!
# Soundness of the finite certificates
-/
namespace Flagship.Containers.Routing.Precision.Spectrum.Nine
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v} [DecidableEq I]
variable {H G A K : Graph V} {W U X Y S F E D B Z : Finset V} {v₀ : V}
variable {w : V → ℝ} {a b c t s p q x y z δ L T ε R η M : ℝ}
variable {i j k d m n h r : ℕ}


variable {f : Fin 9 → Finset V} {P Q R₀ : Finset (Fin 9)} {i₀ j₀ : Fin 9}
abbrev Rules := List Rule

def need (L : Rules) := (L.map Rule.cost).sum
def give (L : Rules) := (L.map Rule.gain).sum
def rate (L : Rules) (P : Set9) := (L.map (Rule.val P)).sum

theorem sound (h : System H W w T f) (L : Rules) (hs : ∀ a ∈ L, a.Valid f) :
    (∑ v ∈ active f, w v * (rate L (row f v) : ℝ)) + give L ≤ (need L : ℝ)*T := by
  induction L with
  | nil => simp [rate,give,need]
  | cons a L ih =>
    have h₁ := Rule.sound h a (hs a List.mem_cons_self)
    have h₂ := ih (fun a ha => hs a (List.mem_cons_of_mem _ ha))
    simp only [rate,give,need,List.map_cons,List.sum_cons,Nat.cast_add,Int.cast_add,
      mul_add,sum_add_distrib,add_mul] at h₂ ⊢
    linarith only [h₁,h₂]

def fits (A B : List Set9) (P : Set9) :=
  P.card ≤ 4 ∧ (∀ R ∈ A, P = R ∨ (P ∩ R).card ≤ 2) ∧ P ∉ B

instance (A B : List Set9) (P : Set9) : Decidable (fits A B P) := by unfold fits;infer_instance

def Checks (L : Rules) (A B : List Set9) :=
  0 < need L ∧ 4*need L ≤ give L ∧
  ∀ P ∈ (univ : Set9).powerset, fits A B P → 0 ≤ rate L P

instance (L : Rules) (A B : List Set9) : Decidable (Checks L A B) := by
  unfold Checks
  infer_instance

theorem deny (h : System H W w T f) {L : Rules} {A B : List Set9}
    (hc : Checks L A B) (ha : ∀ R ∈ A, Occurs f R) (hb : ∀ R ∈ B, ¬ Occurs f R)
    (hl : ∀ a ∈ L, a.Valid f) : False := by
  have hs := sound h L hl
  have hn : 0 ≤ ∑ v ∈ active f, w v * (rate L (row f v) : ℝ) := by
    refine sum_nonneg fun v hv => mul_nonneg (h.pos v).le ?_
    have hr : Occurs f (row f v) := ⟨v,hv,rfl⟩
    suffices 0 ≤ rate L (row f v) by exact_mod_cast this
    refine hc.2.2 _ (mem_powerset.mpr (subset_univ _))
      ⟨h.limit hr,fun R hR => or_iff_not_imp_left.mpr (h.pair hr (ha R hR)),fun hh => hb _ hh hr⟩
  have h₁ : (0:ℝ) < need L := by exact_mod_cast hc.1
  have h₂ : (4:ℝ)*need L ≤ give L := by exact_mod_cast hc.2.1
  linarith only [hs,hn,h₂,mul_lt_mul_of_pos_left h.small h₁]

end
end Flagship.Containers.Routing.Precision.Spectrum.Nine
