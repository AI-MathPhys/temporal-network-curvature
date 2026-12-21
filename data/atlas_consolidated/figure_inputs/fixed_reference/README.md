# Coordinates for Figure 1d and Supplementary Figures S2 and S3

Use **display_x** and **display_y** from [display_coordinates.csv](display_coordinates.csv) for all 16 maps. Join by network_id. Use region_k9 for the nine consensus colours. The 387 network IDs include two separate school-year streams.

We held the original UMAP layout fixed to preserve the locations of the 386 networks whose descriptors did not change. The reference fit included Mangal before date filtering. We standardized its corrected descriptors with the original means and scales and applied UMAP.transform to this one row. The new point replaces the earlier Mangal marker. It is a projection into a reference that included an earlier version of the same network.

| Mangal | x | y | Region |
| --- | ---: | ---: | --- |
| Original reference | 0.151160 | 11.256992 | R3 |
| Display after correction | −0.148569 | 10.527081 | R2 |
| Separate full refit | −3.974823 | 11.780693 | R2 |

The corrected descriptor graph determines region membership. Only Mangal changed region. The separate **refit_x** and **refit_y** fields correspond to umap_x and umap_y in network_panels.csv and Supplementary Data 1. A new fit can move many points. Its axes are independent of the displayed axes.

## Reproduce the display

Run `python project.py` here using Python 3.12 and the versions in reference_parameters.json. The script reads the reference inputs in training order, verifies all 774 reference coordinates to within 0.00001, and projects Mangal from corrected_input.csv. It checks the projected position and writes display_coordinates.csv. The original reference data come from [v1.2](https://doi.org/10.5281/zenodo.25458490), atlas_v1_umap.zip. The v1.3 UMAP archive also includes the full refit and its graph.

We checked all 6,192 vector marker centres against the plotted coordinates after scaling each panel to its marker bounds. Maximum discrepancy was below 0.00012 PDF points. Both categorical panels agree on all nine regions. The six timing and dynamics maps contain 6, 210, 33, 33, 33 and 31 unavailable observations in panel order.
