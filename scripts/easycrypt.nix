{ ecRef
, lib
, stdenv
, fetchFromGitHub
, fetchpatch
, dune
, ocamlPackages
, python3
, why3
, fetchurl
}:

with {

  "dev" = {
    version = "main";
    rev = "????";
    src = builtins.fetchTarball "https://api.github.com/repos/easycrypt/easycrypt/tarball/main";
    extraBuildInputs = [
    (why3.overrideAttrs (o: {
      version = "1.9.0";
      src = fetchurl {
        url = "https://why3.gitlabpages.inria.fr/releases/why3-1.9.0.tar.gz";
        hash = "sha256-VXmTFiFGyRZwCCLVPo+3V/bwPgbSILLI+5alc98PpKk=";
      };
      nativeBuildInputs = o.nativeBuildInputs ++ [ dune ];
    }))
      ocamlPackages.bitwuzla-cxx
      ocamlPackages.ocamlgraph
      ocamlPackages.ppx_sexp_conv
    ];
  };

  "release" = rec {
    version = "2026.06";
    rev = "r${version}";
    src = fetchFromGitHub {
      owner = "easycrypt";
      repo = "easycrypt";
      inherit rev;
      hash = "sha256-+exP4UWfNGZauznLZTA/NkMOHJNstz4oaTqI0bSnkH8=";
    };
    extraBuildInputs = [ why3 ];
  };

}."${ecRef}";

stdenv.mkDerivation rec {
  pname = "easycrypt";
  inherit version src;

  nativeBuildInputs = with ocamlPackages; [
    dune
    findlib
    menhir
    ocaml
    python3.pkgs.wrapPython
  ];

  buildInputs = with ocamlPackages; [
    batteries
    dune-build-info
    dune-site
    markdown
    pcre2
    yojson
    zarith
  ] ++ extraBuildInputs;

  propagatedBuildInputs = [ why3.out ];

  strictDeps = true;

  postPatch = ''
    substituteInPlace dune-project --replace-fail '(name easycrypt)' '(name easycrypt)(version ${rev})'
  '';

  pythonPath = with python3.pkgs; [ pyyaml ];

  installPhase = ''
    runHook preInstall
    dune install --prefix $out ${pname}
    rm -rf $out/lib/easycrypt/ecLib
    rm $out/bin/ec-runtest
    wrapPythonProgramsIn "$out/lib/easycrypt/commands" "$pythonPath"
    runHook postInstall
  '';

}
