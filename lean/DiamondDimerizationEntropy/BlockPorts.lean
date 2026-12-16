module

public import DiamondDimerizationEntropy.BlockPacking
@[expose] public section
namespace DiamondDimerizationEntropy.Blocks
open Grid3 GridIce PairGraph OpenRouting SurfaceBlocks Finset Real
noncomputable section
variable {I : Type} {d m : ℕ}

open CubicWindow
abbrev Shell (m : ℕ) := Fin 5 × Foot m
abbrev Ports (m : ℕ) := Port (Tile m)

def port (x y z : Honey.Side m) (s : Bool) (j : Fin 4) : Ports m :=
  ((⟨Honey.atCell x y z,Honey.at_mem x y z⟩,s),j)

def basePort (p : Foot m) := port p.1 p.2 0 true 3
def outerPort : Shell m → Ports m := fun ⟨j,x,y⟩ =>
  ![port x y (Fin.last _) false 3,
    port 0 x y true 1,port (Fin.last _) x y false 1,
    port x 0 y true 2,port x (Fin.last _) y false 2] j

def bond (k : Ports m) := socket diamond (k.1.1.val,k.1.2) k.2

theorem bond_mem (k : Ports m) : bond k ∈ edges diamond (cube 0 m) :=
  socket_mem _ _ ((mem_nodes _ _).mpr k.1.1.property) _

theorem port_value (X : Block m) (k : Ports m) :
    mark ((asRows m) X).val k = X.val (bond k) := rfl

theorem base_bond (X : Block m) (v : Foot m) : X.val (bond (basePort v)) = floorFace X v := rfl

theorem outer_bond (X : Block m) (v : Shell m) : X.val (bond (outerPort v)) = wall X v := by
  rcases v with ⟨j,x,y⟩
  fin_cases j <;> rfl

theorem base_inj : Function.Injective (basePort (m:=m)) := by
  rintro ⟨x,y⟩ ⟨u,v⟩ h
  have e := congrArg (fun k : Ports m => k.1.1.val) h
  simp [basePort,port,Honey.atCell] at e
  exact Prod.ext (Fin.ext e.1) (Fin.ext e.2)

def Free (k : Ports m) :=
  if k.1.2 then GridIce.src diamond k.2 k.1.1.val ∉ cube 0 m
  else GridIce.dst diamond k.2 k.1.1.val ∉ cube 0 m

theorem base_free (v : Foot m) : Free (basePort v) := by
  simp [Free,basePort,port,Honey.atCell,GridIce.src,off,e3,mem_cube,abs_le]

theorem outer_free (v : Shell m) : Free (outerPort v) := by
  rcases v with ⟨j,x,y⟩
  fin_cases j <;>
    simp [Free,outerPort,port,Honey.atCell,GridIce.src,GridIce.dst,off,diamond,e1,e2,e3,
      mem_cube,abs_le] <;> omega

theorem exposed {t : Finset (Ports m)} (h : ∀ k ∈ t, Free k) :
    Exposed (wiring m) (internal m) t := by
  intro p hp
  obtain ⟨a,b⟩ := within hp
  constructor
  · exact fun g => h _ g (mem_filter.mp hp).2
  intro g
  have e : GridIce.src diamond (wiring m p).2 (wiring m p).1.val ∈ cube 0 m := by
    rw [b,← a,src_dst]
    exact p.1.property
  exact h _ g e

def basePorts (m : ℕ) := univ.image (basePort (m:=m))
def allPorts (m : ℕ) := basePorts m ∪ univ.image outerPort

theorem base_exposed (m : ℕ) : Exposed (wiring m) (internal m) (basePorts m) := by
  apply exposed
  intro k hk
  obtain ⟨v,_,rfl⟩ := mem_image.mp hk
  exact base_free _

theorem all_exposed (m : ℕ) : Exposed (wiring m) (internal m) (allPorts m) := by
  apply exposed
  intro k hk
  rcases mem_union.mp hk with h|h
  · obtain ⟨v,_,rfl⟩ := mem_image.mp h
    exact base_free _
  obtain ⟨v,_,rfl⟩ := mem_image.mp h
  exact outer_free _

end
end DiamondDimerizationEntropy.Blocks
