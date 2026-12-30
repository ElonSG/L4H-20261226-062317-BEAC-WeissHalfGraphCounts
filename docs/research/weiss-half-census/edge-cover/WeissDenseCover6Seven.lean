import WeissDensePage6Seven_000
import WeissDensePage6Seven_001
import WeissDensePage6Seven_002
import WeissDensePage6Seven_003
import WeissDensePage6Seven_004
import WeissDensePage6Seven_005
import WeissDensePage6Seven_006
import WeissDensePage6Seven_007
import WeissDensePage6Seven_008
import WeissDensePage6Seven_009
import WeissDensePage6Seven_010
import WeissDensePage6Seven_011
import WeissDensePage6Seven_012
import WeissDensePage6Seven_013
import WeissDensePage6Seven_014
import WeissDensePage6Seven_015
import WeissDensePage6Seven_016
import WeissDensePage6Seven_017
import WeissDensePage6Seven_018
import WeissDensePage6Seven_019
import WeissDensePage6Seven_020
import WeissDensePage6Seven_021
import WeissDensePage6Seven_022
import WeissDensePage6Seven_023
import WeissDensePage6Seven_024
import WeissDensePage6Seven_025
import WeissDensePage6Seven_026
import WeissDensePage6Seven_027
import WeissDensePage6Seven_028
import WeissDensePage6Seven_029
import WeissDensePage6Seven_030
import WeissDensePage6Seven_031
import WeissDensePage6Seven_032
import WeissDensePage6Seven_033
import WeissDensePage6Seven_034
import WeissDensePage6Seven_035
import WeissDensePage6Seven_036
import WeissDensePage6Seven_037
import WeissDensePage6Seven_038
import WeissDensePage6Seven_039
import WeissDensePage6Seven_040
import WeissDensePage6Seven_041
import WeissDensePage6Seven_042
import WeissDensePage6Seven_043
import WeissDensePage6Seven_044
import WeissDensePage6Seven_045
import WeissDensePage6Seven_046
import WeissDensePage6Seven_047
import WeissDensePage6Seven_048
import WeissDensePage6Seven_049
import WeissDensePage6Seven_050
import WeissDensePage6Seven_051
import WeissDensePage6Seven_052
import WeissDensePage6Seven_053
import WeissDensePage6Seven_054
import WeissDensePage6Seven_055
import WeissDensePage6Seven_056
import WeissDensePage6Seven_057
import WeissDensePage6Seven_058
import WeissDensePage6Seven_059
import WeissDensePage6Seven_060
import WeissDensePage6Seven_061
import WeissDensePage6Seven_062
import WeissDensePage6Seven_063

namespace WeissExecutableCount

theorem dense_cover_6Seven (m : ℕ) (hBound : m < 32768)
    (hM : (tinyEdgeMask 6 m).card = 7)
    (hd : ∀ v, (graph (tinyEdgeMask 6 m)).degree v ≤ 4) :
    ∃ (r : ℕ) (p : Equiv.Perm (Fin 6)), r ∈ denseReps6Seven ∧
      tinyEdgeMask 6 r = (tinyEdgeMask 6 m).map p.toEmbedding.sym2Map := by
  by_cases h0 : m < 512
  · exact densePage6Seven_000 m (by omega) h0 hM hd
  by_cases h1 : m < 1024
  · exact densePage6Seven_001 m (by omega) h1 hM hd
  by_cases h2 : m < 1536
  · exact densePage6Seven_002 m (by omega) h2 hM hd
  by_cases h3 : m < 2048
  · exact densePage6Seven_003 m (by omega) h3 hM hd
  by_cases h4 : m < 2560
  · exact densePage6Seven_004 m (by omega) h4 hM hd
  by_cases h5 : m < 3072
  · exact densePage6Seven_005 m (by omega) h5 hM hd
  by_cases h6 : m < 3584
  · exact densePage6Seven_006 m (by omega) h6 hM hd
  by_cases h7 : m < 4096
  · exact densePage6Seven_007 m (by omega) h7 hM hd
  by_cases h8 : m < 4608
  · exact densePage6Seven_008 m (by omega) h8 hM hd
  by_cases h9 : m < 5120
  · exact densePage6Seven_009 m (by omega) h9 hM hd
  by_cases h10 : m < 5632
  · exact densePage6Seven_010 m (by omega) h10 hM hd
  by_cases h11 : m < 6144
  · exact densePage6Seven_011 m (by omega) h11 hM hd
  by_cases h12 : m < 6656
  · exact densePage6Seven_012 m (by omega) h12 hM hd
  by_cases h13 : m < 7168
  · exact densePage6Seven_013 m (by omega) h13 hM hd
  by_cases h14 : m < 7680
  · exact densePage6Seven_014 m (by omega) h14 hM hd
  by_cases h15 : m < 8192
  · exact densePage6Seven_015 m (by omega) h15 hM hd
  by_cases h16 : m < 8704
  · exact densePage6Seven_016 m (by omega) h16 hM hd
  by_cases h17 : m < 9216
  · exact densePage6Seven_017 m (by omega) h17 hM hd
  by_cases h18 : m < 9728
  · exact densePage6Seven_018 m (by omega) h18 hM hd
  by_cases h19 : m < 10240
  · exact densePage6Seven_019 m (by omega) h19 hM hd
  by_cases h20 : m < 10752
  · exact densePage6Seven_020 m (by omega) h20 hM hd
  by_cases h21 : m < 11264
  · exact densePage6Seven_021 m (by omega) h21 hM hd
  by_cases h22 : m < 11776
  · exact densePage6Seven_022 m (by omega) h22 hM hd
  by_cases h23 : m < 12288
  · exact densePage6Seven_023 m (by omega) h23 hM hd
  by_cases h24 : m < 12800
  · exact densePage6Seven_024 m (by omega) h24 hM hd
  by_cases h25 : m < 13312
  · exact densePage6Seven_025 m (by omega) h25 hM hd
  by_cases h26 : m < 13824
  · exact densePage6Seven_026 m (by omega) h26 hM hd
  by_cases h27 : m < 14336
  · exact densePage6Seven_027 m (by omega) h27 hM hd
  by_cases h28 : m < 14848
  · exact densePage6Seven_028 m (by omega) h28 hM hd
  by_cases h29 : m < 15360
  · exact densePage6Seven_029 m (by omega) h29 hM hd
  by_cases h30 : m < 15872
  · exact densePage6Seven_030 m (by omega) h30 hM hd
  by_cases h31 : m < 16384
  · exact densePage6Seven_031 m (by omega) h31 hM hd
  by_cases h32 : m < 16896
  · exact densePage6Seven_032 m (by omega) h32 hM hd
  by_cases h33 : m < 17408
  · exact densePage6Seven_033 m (by omega) h33 hM hd
  by_cases h34 : m < 17920
  · exact densePage6Seven_034 m (by omega) h34 hM hd
  by_cases h35 : m < 18432
  · exact densePage6Seven_035 m (by omega) h35 hM hd
  by_cases h36 : m < 18944
  · exact densePage6Seven_036 m (by omega) h36 hM hd
  by_cases h37 : m < 19456
  · exact densePage6Seven_037 m (by omega) h37 hM hd
  by_cases h38 : m < 19968
  · exact densePage6Seven_038 m (by omega) h38 hM hd
  by_cases h39 : m < 20480
  · exact densePage6Seven_039 m (by omega) h39 hM hd
  by_cases h40 : m < 20992
  · exact densePage6Seven_040 m (by omega) h40 hM hd
  by_cases h41 : m < 21504
  · exact densePage6Seven_041 m (by omega) h41 hM hd
  by_cases h42 : m < 22016
  · exact densePage6Seven_042 m (by omega) h42 hM hd
  by_cases h43 : m < 22528
  · exact densePage6Seven_043 m (by omega) h43 hM hd
  by_cases h44 : m < 23040
  · exact densePage6Seven_044 m (by omega) h44 hM hd
  by_cases h45 : m < 23552
  · exact densePage6Seven_045 m (by omega) h45 hM hd
  by_cases h46 : m < 24064
  · exact densePage6Seven_046 m (by omega) h46 hM hd
  by_cases h47 : m < 24576
  · exact densePage6Seven_047 m (by omega) h47 hM hd
  by_cases h48 : m < 25088
  · exact densePage6Seven_048 m (by omega) h48 hM hd
  by_cases h49 : m < 25600
  · exact densePage6Seven_049 m (by omega) h49 hM hd
  by_cases h50 : m < 26112
  · exact densePage6Seven_050 m (by omega) h50 hM hd
  by_cases h51 : m < 26624
  · exact densePage6Seven_051 m (by omega) h51 hM hd
  by_cases h52 : m < 27136
  · exact densePage6Seven_052 m (by omega) h52 hM hd
  by_cases h53 : m < 27648
  · exact densePage6Seven_053 m (by omega) h53 hM hd
  by_cases h54 : m < 28160
  · exact densePage6Seven_054 m (by omega) h54 hM hd
  by_cases h55 : m < 28672
  · exact densePage6Seven_055 m (by omega) h55 hM hd
  by_cases h56 : m < 29184
  · exact densePage6Seven_056 m (by omega) h56 hM hd
  by_cases h57 : m < 29696
  · exact densePage6Seven_057 m (by omega) h57 hM hd
  by_cases h58 : m < 30208
  · exact densePage6Seven_058 m (by omega) h58 hM hd
  by_cases h59 : m < 30720
  · exact densePage6Seven_059 m (by omega) h59 hM hd
  by_cases h60 : m < 31232
  · exact densePage6Seven_060 m (by omega) h60 hM hd
  by_cases h61 : m < 31744
  · exact densePage6Seven_061 m (by omega) h61 hM hd
  by_cases h62 : m < 32256
  · exact densePage6Seven_062 m (by omega) h62 hM hd
  exact densePage6Seven_063 m (by omega) hBound hM hd

#print axioms dense_cover_6Seven

end WeissExecutableCount
