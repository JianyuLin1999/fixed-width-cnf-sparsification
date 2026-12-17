import RootPlenty

/-!
# Concentration below for placements into linear sets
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

def goodShape (W : Finset (Fin n)) (C : Host n) (K : ℕ) (ω p : ℝ) :=
  W.card ≤ K ∧ C.card ≤ K ∧ vertices C ⊆ W ∧ C ⊆ pairs n ∧ Sufficient C ω p

def rootedMean (W : Finset (Fin n)) (C : Host n) (p : ℝ) := shapeMass W C p / n

def lowerScale (K c : ℕ) : ℝ := 8*c^K

theorem rootedMean_pos (hn : 0 < n) (hp : 0 < p) (W : Finset (Fin n)) (C : Host n) :
    0 < rootedMean W C p := div_pos (shapeMass_pos hn hp ..) (by positivity)

theorem lowerScale_pos (K : ℕ) (hc : 1 ≤ c) : 0 < lowerScale K c := by
  have : 0 < c := hc
  unfold lowerScale; positivity

theorem rootedMean_ge (hp : 0 < p) (hn : 0 < n) (hu : 1 ≤ ω)
    (hg : goodShape W C K ω p) (h : C.Nonempty) : ω^8 ≤ rootedMean W C p := by
  rw [rootedMean,le_div_iff₀' (by positivity : 0 < (n:ℝ))]
  have hh := hg.2.2.2.2 C Subset.rfl h
  refine le_trans ?_ (hh.trans (show (n:ℝ)^(vertices C).card*p^C.card ≤ shapeMass W C p from
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by exact_mod_cast hn) (card_le_card hg.2.2.1))
      (by positivity)))
  exact mul_le_mul_of_nonneg_left (le_self_pow₀ (one_le_pow₀ hu)
    (Nat.ne_of_gt (card_pos.mpr h))) (by positivity)

theorem reservoir_low (hp : 0 < p) (hp' : p ≤ 1) (hu : 1 ≤ ω) (hc : 1 ≤ c)
    (hg : goodShape W C K ω p) (h : C.Nonempty) (ho : o ∈ W)
    (ht : denseArea T K c) (U : Finset (Fin n))
    (h₀ : lowerScale K c ≤ ω^4) (h₁ : 2*lowerScale K c*overlapCost K 1 ≤ ω^4) :
    coin (pairs n) p (fun G => mark
      (amount (pushGraph C) (places W o U T) G ≤ U.card * rootedMean W C p / lowerScale K c)) ≤
      Real.exp (-(ω^4 * U.card)) := by
  have hn := Nat.zero_lt_of_lt o.isLt
  have hn' : 0 < (n:ℝ) := by positivity
  have hu' : 0 < ω := by linarith
  have hl := lowerScale_pos K hc
  have hm := rootedMean_pos hn hp W C
  have he : (n:ℝ)*rootedMean W C p = shapeMass W C p := mul_div_cancel₀ _ hn'.ne'
  let a := ω^4*lowerScale K c / rootedMean W C p
  have ha : 0 ≤ a := by unfold a; positivity
  have ha' : a ≤ 1 := by
    rw [div_le_iff₀ hm,one_mul]
    refine le_trans ?_ (rootedMean_ge hp hn hu hg h)
    exact (mul_le_mul_of_nonneg_left h₀ (pow_nonneg hu'.le 4)).trans (le_of_eq (by ring))
  have hw := hg.1
  have hk := hg.2.1
  have hv := hg.2.2.1
  have hi := hg.2.2.2.1
  have hs := hg.2.2.2.2
  have hf (f) (h : f ∈ places W o U T) : Set.InjOn f W := (mem_filter.mp h).2.1
  have hbs (f) (h : f ∈ places W o U T) :
      pushGraph C f ⊆ pairs n ∧ (pushGraph C f).card = C.card :=
    ⟨push_simple (hf _ h) hv hi,push_card (hf _ h) hv⟩
  have hbo (f) (h : f ∈ places W o U T) (S) (hs' : S ⊆ places W o U T) :
      a * boost (pushGraph C) S (pushGraph C f) p ≤ 1/2 := by
    have hb := overlap_boost hp o hw hv hi hk ((places_loc W o U T).sub hs')
      (fun _ hg => hf _ (hs' hg)) ((hbs _ h).2.le.trans hk) hs hu
    rw [←he] at hb
    let b := boost (pushGraph C) S (pushGraph C f) p
    have hbb : ω^8 * b ≤ overlapCost K 1 * rootedMean W C p :=
      le_of_mul_le_mul_left (by dsimp [b];linarith) hn'
    unfold a
    rw [div_mul_eq_mul_div,div_le_iff₀ hm]
    apply le_of_mul_le_mul_left _ (pow_pos hu' 4)
    change ω^4 * (ω^4 * lowerScale K c * b) ≤ _
    linarith [mul_le_mul_of_nonneg_left hbb hl.le, mul_le_mul_of_nonneg_right h₁ hm.le]
  have hq : U.card * rootedMean W C p / lowerScale K c ≤
      p^C.card * (places W o U T).card / 8 := by
    rw [div_le_iff₀ hl]
    apply le_of_mul_le_mul_left _ hn'
    have hl' : lowerScale K c = (8:ℝ)*(c:ℝ)^K := rfl
    rw [mul_left_comm,he,hl']
    linarith [places_many ho hw hc ht U C hp]
  refine (amount_low hp.le hp' ha ha' hbs hbo hq).trans_eq ?_
  congr 2
  unfold a
  field_simp

end
end Flagship.Containers.Routing.Universality.Pivot
