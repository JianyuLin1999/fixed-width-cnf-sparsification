import PositiveLift
import SpectralEvaluation
/-! Translate the no-hit estimate for rows of coefficient tables into the
positive-avoidance estimate on the old paper's alphabet of zero sets. -/
namespace ExplicitCNF.Signed
open Finset Phase9.LocalBarrier
open scoped Classical
variable {X : Type*} [Fintype X] [DecidableEq X] {p : ℕ} [Fact p.Prime]

theorem positive_miss_from_rows (r : ℕ) (x : X ↪ ZMod p) (ks : r+2 ≤ Fintype.card X)
    (K : Finset (Finset (X×ZMod p)))
    (density : ((univ : Finset X).powersetCard (r+1)).card * Fintype.card (Fin (r+2) → ZMod p)
        ≤ 48*(r+2)*(∑ I∈(univ : Finset X).powersetCard (r+1),(rowEvent (k:=r+2) x K I).card)) :
    (((letters (k:=r+2) x).filter (avoids K)).card:ℝ)*Fintype.card X
      ≤ 48*(r+2:ℝ)*(r+1)*(letters (k:=r+2) x).card := by
  classical
  let U : Finset (Fin (r+2)→ZMod p) := univ.filter (fun f => avoids K (graph x f))
  let rows := (univ : Finset X).powersetCard (r+1)
  let D := rowEvent (k:=r+2) x K
  have dep (I) (_ : I ∈ rows) (f g : Fin (r+2)→ZMod p)
      (eq : ∀ c∈I,(poly f).eval (x c)=(poly g).eval (x c)) : f∈D I ↔ g∈D I := by
    have e : rowPoints x I f = rowPoints x I g := image_congr (fun c h => Prod.ext rfl (eq c h))
    simp only [D,rowEvent,mem_filter,mem_univ,true_and,e]
  have miss (f) (hf : f ∈ U) (I) (_ : I ∈ rows) : f∉D I := by
    have h := (mem_filter.mp hf).2
    have av : avoids K (rowPoints x I f) :=
      fun P hP ss => h P hP (ss.trans (rowPoints_subset x I f))
    simp [D,rowEvent,av]
  have t := ExplicitSpectrum.cols_missed_count x r (by omega) D dep U miss
  let T : ℝ := rows.card
  let W : ℝ := Fintype.card (Fin (r+2)→ZMod p)
  let G : ℝ := ∑ I∈rows, ((D I).card:ℝ)
  let S : ℝ := Fintype.card X
  let M : ℝ := U.card
  have eqT : rows.card=(Fintype.card X).choose (r+1) := by simp [rows]
  rw [←eqT] at t
  change M * G ≤ (T*(r+1)/S)*W^2 at t
  have d : T*W ≤ 48*(r+2:ℝ)*G := by
    dsimp [T,W,G,D,rows]
    exact_mod_cast density
  have wp : 0<W := by dsimp [W]; positivity
  have tp : 0<T := by dsimp [T];rw [eqT];exact_mod_cast Nat.choose_pos (by omega : r+1≤Fintype.card X)
  have sp : 0<S := by dsimp [S];exact_mod_cast (show 0<Fintype.card X by omega)
  have mn : 0≤M := by dsimp [M];positivity
  have eq : (letters (k:=r+2) x).filter (avoids K) = U.image (graph x) := by
    ext z
    simp only [letters, U, mem_filter,mem_image,mem_univ,true_and]
    constructor
    · rintro ⟨⟨f,rfl⟩,h⟩
      exact ⟨f,h,rfl⟩
    · rintro ⟨f,h,rfl⟩
      exact ⟨⟨f,rfl⟩,h⟩
  rw [eq,card_image_of_injective _ (graph_inj x ks)]
  have wcard : (letters (k:=r+2) x).card=Fintype.card (Fin (r+2)→ZMod p) :=
    (card_image_of_injective _ (graph_inj x ks)).trans card_univ
  rw [wcard]
  change M*S ≤ 48*(r+2:ℝ)*(r+1)*W
  have ts : M*G*S ≤ T*(r+1)*W^2 := by
    apply (le_div_iff₀ sp).mp
    calc
      M*G ≤ (T*(r+1)/S)*W^2 := t
      _ = _ := by ring
  apply le_of_mul_le_mul_right (a:=T*W) _ (mul_pos tp wp)
  nlinarith only [mul_le_mul_of_nonneg_left d (mul_nonneg mn sp.le),
    mul_le_mul_of_nonneg_left ts (show (0:ℝ)≤48*(r+2:ℝ) by positivity)]
#print axioms positive_miss_from_rows
end ExplicitCNF.Signed
