module

/- Adapted from ice-residual-entropy/lean/IceEntropy/PairObstacle.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.PairCarve
public import DiamondDimerizationEntropy.PairLocality
public import DiamondDimerizationEntropy.PairVariance

@[expose] public section
namespace DiamondDimerizationEntropy.PairGraph
open Finset Grid3 GridIce
noncomputable section
variable {a : Tilt} {δ : ℝ} {k j R m L n : ℕ}

variable (D : Finset Cell)

def signal (R L n : ℕ) (t : ℝ) (o : Cell) (z : Chain D) :=
  (2*(R:ℝ)+1)^2*t + 2*planeTotal (late D (routes D z) L n) R o +
    planeTotal (PairGraph.defect D (routes D z) n) R o <
      planeTotal (traceFlux D (routes D z) n) R o

def trigger (m : ℕ) (a : Tilt) (R L n : ℕ) (c t : ℝ) (o : Cell) (z : Chain D) :=
  mass m a z.val.level R o ≤ c ∧ signal D R L n t o z

def incident (R n : ℕ) (u : ℝ) (o : Cell) (z : Chain D) :=
  (2*(R:ℝ)+1)^2*u < planeTotal (PairGraph.defect D (routes D z) n) R o

def horizon (R m n : ℕ) := 2*R + m + 6*n + 6

theorem at_plane (o : Cell) (z w : Chain D) (u : Near o (horizon R m n) z.val w.val) :
    planeTotal (PairGraph.defect D (routes D z) n) R o =
      planeTotal (PairGraph.defect D (routes D w) n) R o :=
  sum_congr rfl fun _ hx => near_defect D (routes D z) (routes D w)
    u (mem_plane.mp hx).1 (by unfold horizon; omega)

theorem trigger_local (m : ℕ) (a : Tilt) (R L n : ℕ) (c t : ℝ) :
    Local diamond D (horizon R m n) (trigger D m a R L n c t) := by
  intro o z w e
  have l : R+6*n+6 ≤ horizon R m n := by unfold horizon; omega
  have eq : planeTotal (late D (routes D z) L n) R o =
      planeTotal (late D (routes D w) L n) R o := sum_congr rfl fun _ hx =>
    near_late D (routes D z) (routes D w) e (mem_plane.mp hx).1 l L
  have v : planeTotal (traceFlux D (routes D z) n) R o =
      planeTotal (traceFlux D (routes D w) n) R o := sum_congr rfl fun _ hx =>
    near_trace D (routes D z) (routes D w) e (mem_plane.mp hx).1 l
  unfold trigger signal
  rw [near_mass e m a R (by unfold horizon; omega),eq,at_plane D o z w e,v]

theorem incident_local (R m n : ℕ) (u : ℝ) :
    Local diamond D (horizon R m n) (incident D R n u) := by
  intro o z w e
  unfold incident
  rw [at_plane D o z w e]

def enough (R H L n : ℕ) (t u : ℝ) :=
  toll R H n + ((2*(R:ℝ)+1)^2*(2*L/n)+16*L*(2*(R:ℝ)+1)) +
    (2*(R:ℝ)+1)^2*u ≤ (2*(R:ℝ)+1)^2*t

theorem prompt (f : Ready a δ k m j) (hr : depth j ≤ R) (w : 2*R+1 ≤ k*j)
    (hn : 0 < n) (le : 2*L ≤ R) {t u : ℝ} (ht : enough R (depth j) L n t u)
    (o : Cell) (sub : cube o (2*R) ⊆ D) (z : Chain D)
    (h : trigger D m a R L n (rate k δ*j^3) t o z) :
    ∃ y : Chain D, incident D R n u o y ∧ SameFar o (2*R+2) z.val y.val ∧
      Retained diamond D o (2*R+2) z.val y.val := by
  obtain ⟨y,s,v,e,b⟩ := carve f hr w hn D o sub z h.1
  have c := compare D (routes D z) (routes D y) e hn le
  have a' : planeTotal (traceFlux D (routes D y) n) R o ≤ toll R (depth j) n :=
    (abs_le.mp b).2
  refine ⟨y,?_,s,v⟩
  have q := h.2
  unfold enough at ht
  unfold signal at q
  unfold incident
  linarith only [c,a',q,ht]

open scoped Classical in
theorem transfer (p : Ready a δ k m j) (hr : depth j ≤ R) (w : 2*R+1 ≤ k*j)
    (hn : 0 < n) (le : 2*L ≤ R) {t u : ℝ} (ht : enough R (depth j) L n t u)
    {S : Finset Cell} (sub : ∀ o ∈ S, cube o (2*R) ⊆ D) {f g h : Tilt} {ε : ℝ}
    (nf : ∀ i, |f i-h i| ≤ ε) (ng : ∀ i, |g i-h i| ≤ ε) :
    award h (2*R+2) * (∑ i ∈ S, LocalEdit.freq (pairLaw diamond D f g)
      (trigger D m a R L n (rate k δ*j^3) t i)) -
      Real.log 2 * (∑ i ∈ S, LocalEdit.freq (pairLaw diamond D f g) (incident D R n u i)) ≤
        (2*(horizon R m n:ℝ)+1)^3*(16*ε*D.card) := by
  exact policy diamond D (by unfold horizon; omega) S nf ng _ _
    (trigger_local D _ _ _ _ _ _ _) (incident_local D _ _ _ _)
    (fun o ho => prompt D p hr w hn le ht o (sub o ho))
end

end DiamondDimerizationEntropy.PairGraph
