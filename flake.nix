{
  description = "enriched-preorder development environment";
  inputs = {
    nixpkgs.url = "github:NixOS/nixpkgs/nixos-unstable";
    Coqtail-mcp = {
      url = "github:park-sunho/Coqtail-mcp/main";
      inputs.nixpkgs.follows = "nixpkgs";
    };
  };

  outputs =
    {
      self,
      nixpkgs,
      Coqtail-mcp,
    }:
    let
      forAllSystems =
        function: nixpkgs.lib.genAttrs nixpkgs.lib.systems.flakeExposed (system: function system);
    in
    {
      devShells = forAllSystems (
        system:
        let
          pkgs = nixpkgs.legacyPackages.${system};
          rocq-core = pkgs.rocq-core_9_2;
          coqtail-mcp = Coqtail-mcp.packages.${system}.coqtail-mcp;
        in
        {
          default = pkgs.mkShell {
            buildInputs = [
              rocq-core
              coqtail-mcp
            ];
          };
        }
      );
    };
}
