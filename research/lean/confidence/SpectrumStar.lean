import SpectrumHub

/-!
# The overlap graph on four covers is a star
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

def dominant (a b c d e f : Prop) := a ∧ b ∧ c ∧ ¬ d ∧ ¬ e ∧ ¬ f

def shape (a b c d e f : Prop) :=
  dominant a b c d e f ∨ dominant a d e b c f ∨
    dominant b d f a c e ∨ dominant c e f a b d

def strong (w : V → ℝ) (B D : Finset V) := 3/7 ≤ mass w (B ∩ D)

theorem strong_symm (w : V → ℝ) (B D : Finset V) : strong w B D = strong w D B := by
  unfold strong; rw [inter_comm]

theorem dominant_at (hw : ∀ v, 0 < w v) (hc : Costly H w T)
    (hb : Pure H W w T B) (hd : Pure H W w T D) (hf : Pure H W w T F)
    (hs : Pure H W w T S) (hbd : B ≠ D) (hbf : B ≠ F) (hbs : B ≠ S)
    (hdf : D ≠ F) (hds : D ≠ S) (hfs : F ≠ S) (ht : T ≤ 11/7)
    (h : B ⊆ D ∪ F ∪ S) :
    3/2 ≤ T ∧ dominant (strong w B D) (strong w B F) (strong w B S)
      (strong w D F) (strong w D S) (strong w F S) := by
  have h₁ : B ⊆ D ∪ S ∪ F := by rwa [union_right_comm]
  have h₂ : B ⊆ F ∪ S ∪ D := by rwa [union_comm _ D,←union_assoc]
  have a := center_total hw hc hb hd hf hs hbd hbf hbs h
  have b := center_total hw hc hb hd hs hf hbd hbs hbf h₁
  have c := center_total hw hc hb hf hs hd hbf hbs hbd h₂
  refine ⟨a.1,?_,?_,?_,?_,?_,?_⟩
  · unfold strong; linarith [c.2.1]
  · unfold strong; linarith [b.2.1]
  · unfold strong; linarith [a.2.1]
  · exact (center_small hw hc hb hd hf hs hbd hbf hbs hdf h ht).not_ge
  · exact (center_small hw hc hb hd hs hf hbd hbs hbf hds h₁ ht).not_ge
  exact (center_small hw hc hb hf hs hd hbf hbs hbd hfs h₂ ht).not_ge

theorem star (hw : ∀ v, 0 < w v) (hr : ranked H W 3) (hc : Costly H w T)
    (hb : Pure H W w T B) (hd : Pure H W w T D) (hf : Pure H W w T F)
    (hs : Pure H W w T S) (hbd : B ≠ D) (hbf : B ≠ F) (hbs : B ≠ S)
    (hdf : D ≠ F) (hds : D ≠ S) (hfs : F ≠ S) (ht : T ≤ 11/7) :
    3/2 ≤ T ∧ shape (strong w B D) (strong w B F) (strong w B S)
      (strong w D F) (strong w D S) (strong w F S) := by
  rcases center_exists hw hr hc hb hd hf hs hbd hbf hbs hdf hds hfs ht with h|h|h|h
  · obtain ⟨hl,ha⟩ := dominant_at hw hc hb hd hf hs hbd hbf hbs hdf hds hfs ht h
    exact ⟨hl,.inl ha⟩
  · obtain ⟨hl,ha⟩ := dominant_at hw hc hd hb hf hs hbd.symm hdf hds hbf hbs hfs ht h
    rw [strong_symm w D B] at ha
    exact ⟨hl,.inr (.inl ha)⟩
  · obtain ⟨hl,ha⟩ := dominant_at hw hc hf hb hd hs hbf.symm hdf.symm hfs hbd hbs hds ht h
    rw [strong_symm w F B,strong_symm w F D] at ha
    exact ⟨hl,.inr (.inr (.inl ha))⟩
  obtain ⟨hl,ha⟩ := dominant_at hw hc hs hb hd hf hbs.symm hds.symm hfs.symm hbd hbf hdf ht h
  rw [strong_symm w S B,strong_symm w S D,strong_symm w S F] at ha
  exact ⟨hl,.inr (.inr (.inr ha))⟩

end
end Flagship.Containers.Routing.Precision.Spectrum
